import RCompress.Cost.FlagLower

namespace RCompress.Deflate.Splice.Patch
open Wire Align

variable {orig : Bytes} {xs ps : List Piece} {h : Bits} {cap : Nat}

theorem exactCount (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0) :
    let n := (changed orig (commit (xs++ps))).length
    (n = 1 ↔ Pad.matchBits h (before (endAt 0 xs) ps)) ∧
      (n = 2 ↔ ¬Pad.matchBits h (before (endAt 0 xs) ps)) := by
  intro n
  let edits := changed orig (commit (xs++ps))
  have unique : edits.Nodup := List.Pairwise.filter _ List.nodup_range
  have member := flagged loc aligned
  have each (i) (hi : i ∈ edits) :
      i = flag 0 xs/8 ∨ i = endAt 0 xs/8 ∧ ¬Pad.matchBits h (before (endAt 0 xs) ps) := by
    obtain ⟨seen,ne⟩ := List.mem_filter.mp hi
    exact (changes loc aligned (List.mem_range.mp seen)).mp (Ne.symm (bne_iff_ne.mp ne))
  by_cases yes : Pad.matchBits h (before (endAt 0 xs) ps)
  · have sub : edits ⊆ [flag 0 xs/8] := fun i hi =>
      List.mem_singleton.mpr ((each i hi).resolve_right (fun h => h.2 yes))
    have le : n ≤ 1 := unique.length_le_of_subset sub
    have low : 0 < n := List.length_pos_iff.mpr (List.ne_nil_of_mem member)
    simp [yes,show n = 1 by omega]
  · have sub : edits ⊆ [flag 0 xs/8,endAt 0 xs/8] := by
      intro i hi
      rcases each i hi with eq|⟨eq,_⟩ <;> simp [eq]
    have le : n ≤ 2 := unique.length_le_of_subset sub
    obtain ⟨room,diff⟩ := tailMismatch loc aligned yes
    have seen : endAt 0 xs/8 ∈ edits :=
      List.mem_filter.mpr ⟨List.mem_range.mpr room,bne_iff_ne.mpr (Ne.symm diff)⟩
    have two : [flag 0 xs/8,endAt 0 xs/8].Nodup := by simp [Nat.ne_of_lt loc.earlier]
    have low : 2 ≤ n := two.length_le_of_subset (by simp [List.cons_subset,seen,member,edits])
    simp [yes,show n = 2 by omega]

theorem oneEdit (loc : Located orig xs h) :
    (∃ m, Pad.pick (endAt 0 xs) cap h = some m) ↔
      ∃ ps, Parts .complete ps [] ∧ ps.length ≤ cap ∧ endAt 0 (xs++ps)%8 = 0 ∧
        (changed orig (commit (xs++ps))).length = 1 := by
  rw [Pad.possible loc.padding]
  constructor
  · rintro ⟨ps,fit⟩
    have ok := Pad.aligned fit
    exact ⟨ps,fit.valid,fit.count,ok,(exactCount loc ok).1.mpr fit.agrees⟩
  · rintro ⟨ps,valid,le,aligned,one⟩
    exact ⟨_,valid,le,by rwa [append] at aligned,(exactCount loc aligned).1.mp one⟩

end RCompress.Deflate.Splice.Patch
