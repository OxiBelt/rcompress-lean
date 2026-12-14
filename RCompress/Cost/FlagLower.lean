import RCompress.Cost.FlagRanges

namespace RCompress.Deflate.Splice.Patch
open Wire Align

variable {orig : Bytes} {xs ps : List Piece} {h : Bits}

theorem tailMismatch (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0)
    (no : ¬Pad.matchBits h (before (endAt 0 xs) ps)) :
    endAt 0 xs/8 < orig.length ∧ (commit (xs++ps))[endAt 0 xs/8]? ≠ orig[endAt 0 xs/8]? := by
  have diff := mt (whole loc aligned).mp no
  have eq (j : Nat) (earlier : j < orig.length) (late : ¬j < endAt 0 xs/8) :
      j = endAt 0 xs/8 := by
    have size := loc.size
    have short := loc.padding
    unfold padding at short
    omega
  have last := loc.earlier
  by_cases bad : endAt 0 xs/8 < orig.length ∧
      (commit (xs++ps))[endAt 0 xs/8]? ≠ orig[endAt 0 xs/8]?
  · exact bad
  exfalso;apply diff
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  next early =>
    by_cases old : j < endAt 0 xs/8
    · exact prior loc aligned old
    rw [eq j early old,resetSame (Nat.ne_of_lt last)]
    exact Classical.byContradiction (fun ne => bad ⟨by omega,ne⟩)
  next high =>
    rw [List.getElem?_eq_none (by rw [resetLength];omega)]

theorem changes (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0)
    {j : Nat} (inRange : j < orig.length) :
    (commit (xs++ps))[j]? ≠ orig[j]? ↔ j = flag 0 xs/8 ∨
      (j = endAt 0 xs/8 ∧ ¬ Pad.matchBits h (before (endAt 0 xs) ps)) := by
  by_cases fits : Pad.matchBits h (before (endAt 0 xs) ps)
  · have cmp := congrArg (fun (b : Bytes) => b[j]?) ((whole loc aligned).mpr fits)
    simp only [List.getElem?_take,ite_eq_left inRange] at cmp
    rw [cmp,outside loc.bit];simp [fits]
  by_cases live : j < endAt 0 xs/8
  · rw [prior loc aligned live,outside loc.bit];omega
  have count := loc.size
  have cap := loc.padding
  unfold padding at cap
  have atEnd : j = endAt 0 xs/8 := by omega
  rw [atEnd]
  exact iff_of_true (tailMismatch loc aligned fits).2 (.inr ⟨rfl,fits⟩)

def changed (a b : Bytes) := (List.range a.length).filter (fun j => a[j]? != b[j]?)

def indexed (a b : Array UInt8) := (List.range a.size).filter (fun j => a[j]? != b[j]?)

theorem indexed_eq (a b : Bytes) : indexed a.toArray b.toArray = changed a b := by
  simp [indexed,changed]

theorem flagged (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0) :
    flag 0 xs/8 ∈ changed orig (commit (xs++ps)) := by
  have bound : flag 0 xs / 8 < orig.length := by have := loc.earlier;have := loc.size;omega
  exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,bne_iff_ne.mpr
    (Ne.symm ((changes loc aligned bound).mpr (.inl rfl)))⟩

end RCompress.Deflate.Splice.Patch
