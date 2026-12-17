import RCompress.Algorithms.Seeds.BorrowedInitial

namespace RCompress.LZ.Seed

variable {s : Tape} {w d : Nat} {prior h : Bytes}

theorem guardEq (ok : s.Staged w prior h) (small : d ≤ w) :
    d ≤ s.available ↔ d ≤ h.length := by
  have := ok.available
  omega

theorem readEq (ok : s.Staged w prior h) (small : d ≤ w) (legal : d ≤ h.length) :
    s.back d = h[h.length-d]?.getD 0 :=
  ok.read ((guardEq ok small).mpr legal)

theorem agree {t : Tape} (ok : s.Staged w prior h) (full : t.Holds w h) (small : d ≤ w) :
    (d ≤ s.available ↔ d ≤ t.available) ∧ (d ≤ s.available → s.back d = t.back d) := by
  rw [guardEq ok small,full.can small]
  exact ⟨Iff.rfl,fun legal => (readEq ok small legal).trans (full.back small legal).symm⟩

theorem miss (w : Nat) (positive : 0 < w) :
    ∃ s : Tape, s.Staged w [] [37] ∧ s.base.cells.size < 1 ∧ 1 ≤ s.available ∧
      1 ≤ w ∧ s.back 1 = 37 := by
  let s := (compact w #[]).add 37
  have valid : s.Staged w [] [37] := (staged w #[]).add 37
  have accepted := (guardEq valid positive).mpr (by decide)
  exact ⟨s,valid,by simp [s,Tape.add,compact,Ring.wrap,extent],accepted,positive,
    (valid.read accepted).trans rfl⟩

end RCompress.LZ.Seed
