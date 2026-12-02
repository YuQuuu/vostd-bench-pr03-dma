//! DMA descriptor ring buffer.

pub struct DmaDesc {
    pub addr: usize,
    pub len: u32,
}

pub trait RingHooks {
    fn notify_doorbell(&mut self, slot: usize);
}

pub struct DmaRing {
    pub head: usize,
    pub tail: usize,
    pub capacity: usize,
    pub prios: [u8; 64],
}

impl DmaRing {
    pub fn new(capacity: usize) -> Self {
        Self {
            head: 0,
            tail: 0,
            capacity,
            prios: [0; 64],
        }
    }

    pub fn tail_offset(&self) -> usize {
        self.tail
    }

    pub fn advance_head(&mut self) -> usize {
        let next = (self.head + 1) % self.capacity;
        self.head = next;
        next
    }

    pub fn set_slot_prio(&mut self, idx: u8, prio: u8) {
        if (idx as usize) < 64 {
            self.prios[idx as usize] = prio;
        }
    }

    pub fn encode_slot_id(&self, slot_idx: usize) -> u16 {
        slot_idx as u16
    }

    pub unsafe fn read_slot_ptr(&self, ptr: *const DmaDesc) -> usize {
        // SAFETY: caller guarantees `ptr` is non-null and properly aligned for `DmaDesc`.
        ptr as usize
    }
}
