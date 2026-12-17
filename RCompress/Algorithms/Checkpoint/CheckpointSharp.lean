import RCompress.Algorithms.Checkpoint.PositionCap

namespace RCompress.LZ.Checkpoint
open Credit

/-- Seek the oldest available byte. The far end of this copy and
    the recent suffix occupy opposite ends of the initial base. -/
theorem sharp {p : Limits} {h : Bytes} {r m : Nat} (cap : r ≤ p.window)
    (nonempty : 0 < min h.length p.window) (pos : 0 < m)
    (lo : p.minLength ≤ m) (hi : m ≤ p.maxLength) :
    let d := min h.length p.window
    let ts := [Token.copy d m]
    ∃ x, Expands p h ts x ∧ x.length = m ∧
      (addresses h.length r ts).length = min d (max r m) := by
  intro d ts
  have legal : Step p h (.copy d m) (scalar h d m) :=
    ⟨⟨Nat.min_le_right ..,pos,lo,hi⟩,scalar_length ..,scalar_spec nonempty (Nat.min_le_left ..)⟩
  have valid : Expands p h ts (scalar h d m) := by
    simpa only [List.append_nil] using Expands.cons legal (.nil _)
  refine ⟨_,valid,scalar_length ..,Nat.le_antisymm ?_ ?_⟩
  · simpa [d,scalar_length] using keyBound valid cap
  let k := min (d-m) (r-m)
  let js := List.range k ++ List.range' (d-m) (min d m)
  have unique : js.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range,List.nodup_range' 1,?_⟩
    intro a left b right
    rw [List.mem_range] at left
    rw [List.mem_range'_1] at right
    unfold k at left
    omega
  have sub : js ⊆ addresses h.length r ts := by
    intro j hit
    rw [member]
    rcases List.mem_append.mp hit with low|high
    · left
      rw [live,residual,count valid,scalar_length]
      rw [List.mem_range] at low
      unfold k d at low
      omega
    · right
      rw [List.mem_range'_1] at high
      exact Or.inl (show j < d ∧ d ≤ j+m by omega)
  have len : js.length = min d (max r m) := by
    unfold js
    rw [List.length_append,List.length_range,List.length_range']
    unfold k
    omega
  exact Nat.le_trans (Nat.le_of_eq len.symm) (unique.length_le_of_subset sub)

end RCompress.LZ.Checkpoint
