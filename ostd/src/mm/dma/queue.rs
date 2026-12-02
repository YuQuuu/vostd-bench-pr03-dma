//! High-level DMA submission queue.

use super::ring_buf::DmaRing;

pub fn reset_all_priorities(ring: &mut DmaRing, count: u8) {
    let mut i: u8 = 0;
    while i < count {
        ring.set_slot_prio(i, 0);
        i = i.wrapping_add(1);
    }
}

pub fn configure_priority(ring: &mut DmaRing, idx: u8, prio: u8) {
    ring.set_slot_prio(idx, prio);
}
