import RCompress.Algorithms.Reservation.WordIntervals

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

/-- Reference semantics of one 64-lane population count. -/
def population (x : Nat) := (List.range 64).countP x.testBit

def segment (x : UInt64) (offset count : Nat) :=
  population ((x.toNat >>> offset) % 2^count)

theorem lanes (x : UInt64) (offset n : Nat) (small : n ≤ 64) :
    segment x offset n =
      (List.range n).countP (fun i => x.toNat.testBit (offset+i)) := by
  rw [segment,population]
  conv => lhs;arg 2;rw [← Nat.add_sub_of_le small,List.range_add]
  rw [List.countP_append]
  have outside : ((List.range (64-n)).map (fun i => n+i)).countP
      ((x.toNat >>> offset) % 2^n).testBit = 0 := by
    rw [List.countP_eq_zero]
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    simp [Nat.testBit_mod_two_pow,show ¬ n+j < n by omega]
  rw [outside,Nat.add_zero]
  apply List.countP_congr
  intro i mem
  simp [Nat.testBit_mod_two_pow,List.mem_range.mp mem,Nat.testBit_shiftRight]

theorem exactSegment (b : Words) {high n : Nat} (live : 0 < n) (inside : n ≤ high) :
    let k := width high n
    let low := high-k
    segment (word b ((high-1)/64)) (low%64) k = hits b low k := by
  intro k low
  rw [lanes _ _ _ (fitsChunk live inside).2.2.1,hits,List.range'_eq_map_range,List.countP_map]
  apply List.countP_congr
  intro i mem
  have bounds := sameWord live inside (List.mem_range.mp mem)
  change _ ↔ marked b ((high-width high n)+i) = true
  rw [marked,bounds.1,bounds.2]

end Wide

end Marks

end RCompress.LZ.Reservation
