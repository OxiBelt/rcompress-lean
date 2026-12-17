import RCompress.Algorithms.Reservation.BitPositions

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def middle (v : Nat) := (List.range ((v+1).log2-1)).countP
  (fun i => (v+1).testBit (i+1))

theorem partition (p : Nat → Bool) (ns : List Nat) :
    (ns.filter (fun i => !p i)).length + ns.countP p = ns.length := by
  induction ns with
  | nil => simp
  | cons i ns ih =>
    cases h : p i <;> simp only [List.filter_cons,List.countP_cons,h,List.length_cons,
      Bool.not_false,Bool.not_true,↓reduceIte] <;> simp_all <;> omega

theorem inner (v : Nat) (live : 0 < v) :
    (positions v).length + middle v = (v+1).log2 := by
  have pos := positiveDepth twice live
  rw [Levels.count] at pos
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (v+1).log2 ≠ 0)
  have last : keep v k = true := by simp [keep,eq]
  have low : (List.range k).filter (keep v) =
      (List.range k).filter (fun i => !(v+1).testBit (i+1)) := by
    apply List.filter_congr
    intro i mem
    have := List.mem_range.mp mem
    simp only [keep,eq]
    rw [beq_eq_false_iff_ne.mpr (by omega),Bool.false_or]
  rw [positions,eq,List.range_succ,List.filter_append,low,middle,eq]
  have parts := partition (fun i => (v+1).testBit (i+1)) (List.range k)
  rw [List.length_range] at parts
  simp only [List.filter_cons,last,↓reduceIte,List.filter_nil,List.length_append,List.length_cons,
    List.length_nil,Nat.succ_sub_one]
  omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
