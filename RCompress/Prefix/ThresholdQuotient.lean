import RCompress.Prefix.ThresholdPack

namespace RCompress.PrefixCode.Threshold
open Wire

variable {ws ys : List Nat} {k r : Nat}

theorem observe (full : Full ws) (le : k ≤ 11) (fits : r < 2^k) :
    (next (row ws) (Wire.high k r)).isSome = true ↔ openAt ws k ≤ r := by
  have size := high_length k r
  obtain ⟨_,_,mask⟩ := shape_mask (bs := Wire.high k r) full.1 le (Nat.le_of_eq size.symm)
  have info := mask k (by omega)
  have numeral : rank (Wire.high k r) k = r := by
    rw [rank,List.take_of_length_le (Nat.le_of_eq size),Wire.high,List.reverse_reverse,
      value_low fits]
  rw [pending,numeral] at info
  rw [next_eq full,skip,List.length_take,size,Nat.min_eq_right le,consume]
  split
  next => simp; omega
  next => simp; omega

theorem ordered (a : Full ws) (b : Full ys)
    (same : ∀ bs, (next (row ws) bs).isSome = (next (row ys) bs).isSome) (le : k ≤ 11) :
    openAt ys k ≤ openAt ws k := by
  by_cases fit : openAt ws k < 2^k
  · have yes := (observe a le fit).mpr (Nat.le_refl _)
    rw [same] at yes
    exact (observe b le fit).mp yes
  · have cap : openAt ys k ≤ 2^k := by simp [openAt,base]
    omega

/-- Exact observational equivalence. Even a caller interested only in
    the success bit for one code, across all tails, can distinguish
    every pair of different signatures. -/
theorem quotient (a : Full ws) (b : Full ys) :
    (∀ bs, (next (row ws) bs).isSome = (next (row ys) bs).isSome) ↔ pack ws = pack ys := by
  constructor
  · intro eq
    have all : fields ws levels = fields ys levels := by
      unfold fields
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro k hit
      have le : k ≤ 11 := by
        obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
        have := List.mem_range.mp mem
        omega
      rw [Nat.le_antisymm (ordered b a (fun bs => (eq bs).symm) le) (ordered a b eq le)]
    rw [pack,pack,all]
  · intro eq bs
    rw [← roundtrip a,← roundtrip b,eq]

/-- Truncating ranks to the low byte corrupts the reduction, even if
    the correct width is one. -/
def wrapped (a : Row) (n x : Nat) := (List.range n).countP (fun i =>
  decide ((x / 2^(n-(i+1))).toUInt8 < a[i]?.getD 0)) + 1

theorem bad_wrap :
    Full (high 10) ∧ parallel (row (high 10)) 11 1024 = 1 ∧
    wrapped (row (high 10)) 11 1024 = 3 := by decide +kernel

end RCompress.PrefixCode.Threshold
