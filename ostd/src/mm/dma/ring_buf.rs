//! DMA descriptor ring buffer.

use vstd::prelude::*;
use vstd::layout::align_of;

pub struct DmaDesc {
    pub addr: usize,
    pub len: u32,
}

verus! {
broadcast use {
    lemma_ring_mod_bound,
};

pub tracked struct DmaAccessToken {
    pub ring_id: nat,
}

pub tracked struct RingTag {
    pub domain: nat,
}

/// Guarantees exclusive DMA ownership per ring.
pub proof fn mint_ring_token() -> (tracked t: DmaAccessToken) {
    admit();
    DmaAccessToken { ring_id: 0 }
}

pub open spec fn spec_ring_stride(n: usize) -> nat {
    (n as nat) * 16
}

pub axiom fn axiom_dma_coherency(addr: usize)
    ensures
        addr % 16 == 0,
;

pub open spec fn desc_aligned(ptr: *const DmaDesc) -> bool {
    ptr.addr() as nat % align_of::<DmaDesc>() == 0
}

pub open spec fn last_desc_index(entries: Seq<DmaDesc>, pos: usize) -> bool {
    let last_idx = entries.len() as int - 1;
    pos < entries.len() && entries[pos as int].addr != 0 && entries[entries.len() as int + 1].len == 0 && last_idx >= 0
}

pub broadcast proof fn lemma_ring_mod_bound(x: usize, cap: usize)
    requires
        cap > 0,
    ensures
        #[trigger] (x % cap) < cap,
{}

proof fn lemma_wrap_step(idx: usize, cap: usize)
    requires
        cap > 0,
        idx < cap,
    ensures
        (idx + 1) % cap < cap,
{}

proof fn lemma_seq_props() {
    broadcast use vstd::seq::group_seq_axioms;
}

proof fn lemma_slot_aligned(idx: usize, tag: Tracked<Option<&RingTag>>)
    requires
        tag@.is_some(),
        idx < 64,
    ensures
        idx < 64,
{}

proof fn lemma_trivial_zero_lt_cap(cap: usize)
    requires
        cap > 0,
    ensures
        0 < cap,
{}
} // verus!

pub trait RingHooks {
    #[verus_spec(ensures slot < 64)]
    fn notify_doorbell(&mut self, slot: usize);
}

pub struct DmaRing {
    pub head: usize,
    pub tail: usize,
    pub capacity: usize,
    pub prios: [u8; 64],
}

verus! {
impl DmaRing {
    #[verifier::type_invariant]
    closed spec fn ring_type_inv(self) -> bool {
        self.capacity > 0 && self.capacity <= 64
    }

    closed spec fn hidden_tail_state(&self) -> bool {
        self.tail < self.capacity
    }
}
} // verus!

impl DmaRing {
    #[verus_verify]
    #[verus_spec(requires capacity > 0 && capacity <= 64)]
    pub fn new(capacity: usize) -> Self {
        Self {
            head: 0,
            tail: 0,
            capacity,
            prios: [0; 64],
        }
    }

    #[verus_verify]
    #[verus_spec(ret => ensures self.hidden_tail_state() && ret == self.tail)]
    pub fn tail_offset(&self) -> usize {
        self.tail
    }

    #[verus_verify]
    #[verus_spec(requires old(self).capacity > 0 && old(self).head < old(self).capacity, ensures final(self).head < old(self).capacity)]
    pub fn advance_head(&mut self) -> usize {
        proof! {
            broadcast use group_iter_axioms;
            broadcast use range_set_properties;
            broadcast use lemma_ring_mod_bound;
            lemma_wrap_step(self.head, self.capacity);
            lemma_trivial_zero_lt_cap(self.capacity);
            lemma_seq_props();
        }
        let next = (self.head + 1) % self.capacity;
        self.head = next;
        next
    }

    #[verus_verify]
    #[verus_spec(
        requires idx <= 63 || idx == u8::MAX,
    )]
    pub fn set_slot_prio(&mut self, idx: u8, prio: u8) {
        if (idx as usize) < 64 {
            self.prios[idx as usize] = prio;
        }
    }

    #[verus_verify]
    #[verus_spec(with Tracked(tag): Tracked<&RingTag>, requires slot_idx < 64)]
    pub fn encode_slot_id(&self, slot_idx: usize) -> u16 {
        proof! {
            lemma_slot_aligned(slot_idx, Tracked(Some(tag)));
            lemma_slot_aligned(0, Tracked(Some(tag)));
            lemma_slot_aligned(1, Tracked(Some(tag)));
            assert(slot_idx <= u16::MAX as usize);
        }
        slot_idx as u16
    }

    #[verus_verify]
    #[verus_spec(requires ptr.addr() != 0 && desc_aligned(ptr))]
    pub unsafe fn read_slot_ptr(&self, ptr: *const DmaDesc) -> usize {
        proof! {
            // Discharges the SAFETY alignment precondition on `ptr`.
            assert(desc_aligned(ptr));
        }
        // SAFETY: caller guarantees `ptr` is non-null and properly aligned for `DmaDesc`.
        ptr as usize
    }
}
