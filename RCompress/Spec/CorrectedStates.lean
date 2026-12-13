import RCompress.Formats.Zstd.FSE.Appendix
import RCompress.Formats.Zstd.Repeat

namespace RCompress.Zstd.Errata
open Wire FSE

/-- The corrected state-zero entries and their actual transition widths. -/
def ZeroCell (t : Table) (w : Nat) :=
  ∀ n, n < 2^w → ∀ tail, t.step 0 (high w n++tail) = some (0,n,tail)

theorem zeroCell {t : Table} {w : Nat} (entry : t.cells[0]? = some ⟨0,⟨w,0⟩⟩) : ZeroCell t w := by
  intro n fits tail
  simp [Table.step,entry,readHigh_emit fits]

theorem eid6441 : ZeroCell llTable 4 ∧ ZeroCell mlTable 6 ∧ ZeroCell ofTable 5 :=
  ⟨zeroCell (by rw [ll_appendix];rfl),zeroCell (by rw [ml_appendix];rfl),
    zeroCell (by rw [of_appendix];rfl)⟩

theorem duplicatesFail : llTable.step 0 [] = none ∧ mlTable.step 0 [] = none ∧
    ofTable.step 0 [] = none := by
  unfold Table.step;rw [ll_appendix,ml_appendix,of_appendix];exact ⟨rfl,rfl,rfl⟩

/-- Input is offset value followed by literal count. -/
def history (r : Repeats) : List (Nat × Nat) → Option (List Repeats)
  | [] => some []
  | (v,l)::xs => do
    let next ← resolve r l v
    let more ← history next xs
    return next::more

inductive Matches : Repeats → List (Nat × Nat) → List Repeats → Prop where
  | nil (r : Repeats) : Matches r [] []
  | cons {r s : Repeats} {v l xs rows} :
      Transition r l v s → Matches s xs rows → Matches r ((v,l)::xs) (s::rows)

theorem trace_iff {r : Repeats} {xs : List (Nat × Nat)} {rows : List Repeats} :
    history r xs = some rows ↔ Matches r xs rows := by
  induction xs generalizing r rows with
  | nil =>
    constructor
    · intro h;cases h;exact .nil _
    · intro h;cases h;rfl
  | cons p xs ih =>
    obtain ⟨v,l⟩ := p
    constructor
    · intro h
      rw [history] at h
      obtain ⟨s,one,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      exact .cons (resolve_iff.mp one) (ih.mp rest)
    · intro h
      cases h with
      | cons t rest => simp [history,resolve_iff.mpr t,ih.mpr rest]

def throughEight : List (Nat × Nat) :=
  [(1114,11),(1,22),(2225,22),(1114,111),(3336,33),(2,22),(3,33),(3,0)]

def states : List Repeats :=
  [⟨1111,1,4⟩,⟨1111,1,4⟩,⟨2222,1111,1⟩,⟨1111,2222,1111⟩,
   ⟨3333,1111,2222⟩,⟨1111,3333,2222⟩,⟨2222,1111,3333⟩,⟨2221,2222,1111⟩]

theorem eid6442 (rows : List Repeats) :
    Matches initial (throughEight++[(1,0)]) rows ↔ rows = states++[⟨2222,2221,1111⟩] := by
  have run : history initial (throughEight++[(1,0)]) = some (states++[⟨2222,2221,1111⟩]) := rfl
  rw [← trace_iff,run,Option.some.injEq,eq_comm]

theorem lastCellConflict :
    ¬ Matches initial (throughEight++[(1,0)]) (states++[⟨2222,2221,3333⟩]) := by
  rw [eid6442];decide +kernel

theorem finalSlot (r : Repeats) (s : Repeats) (ok : Transition r 0 1 s) :
    s.third = r.third := by
  have h := resolve_iff.mpr ok
  change some (Repeats.mk r.second r.first r.third) = some s at h
  cases h;rfl

end RCompress.Zstd.Errata
