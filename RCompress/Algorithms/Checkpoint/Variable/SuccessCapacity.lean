import RCompress.Algorithms.Checkpoint.Variable.SuccessUnrank
import RCompress.Algorithms.Checkpoint.Variable.LengthBits

namespace RCompress.LZ.Checkpoint.Variable
open Credit

theorem injectStates (slots : Nat) (pos : 0 < slots) (total : Nat)
    (point : Nat → Bytes) (f : Bytes → Nat)
    (bounded : ∀ i, i < slots → f (point i) < total)
    (separateLabels : ∀ i j, i < slots → j < slots → f (point i) = f (point j) → i = j) :
    slots ≤ total := by
  apply (Numbering.numbers slots pos).minimum (fun i => f (point i.val)) _ total
    (fun i => bounded _ i.isLt)
  intro i j e
  exact Fin.ext (separateLabels _ _ i.isLt j.isLt e)

theorem capacityPos (r : Nat) (ts : List Token) : 0 < capacity r ts := by
  unfold capacity
  dsimp only
  split
  · exact Nat.two_pow_pos _
  · exact Nat.lt_of_lt_of_le (positive _) (bounds ..).1

variable {p : Limits} {ts : List Token} {r : Nat}

/-- The cap and the parse are shared metadata. Exact old length is not supplied. -/
theorem lower (valid : Supported p ts) (save : Bytes → Nat) (slots : Nat)
    (small : ∀ a : Bytes, (Credit.bill ts).seed ≤ a.length → save a < slots)
    (faithful : ∀ a b : Bytes, (Credit.bill ts).seed ≤ a.length →
      (Credit.bill ts).seed ≤ b.length → save a = save b →
      observe p r a ts = observe p r b ts) : capacity r ts ≤ slots := by
  refine injectStates _ (capacityPos ..) slots (source r ts) save
    (fun _ lo => small _ (sourceSpan lo).1) ?_
  intro i j left right same
  have a := (sourceSpan left).1
  have b := (sourceSpan right).1
  have equal := (exactLabel valid a b r).mp (faithful _ _ a b same)
  rwa [onto left,onto right] at equal

theorem optimal (valid : Supported p ts) (r : Nat) (slots : Nat) :
    (∃ save : Bytes → Nat, (∀ a : Bytes, (Credit.bill ts).seed ≤ a.length → save a < slots) ∧
      ∀ a b : Bytes, (Credit.bill ts).seed ≤ a.length → (Credit.bill ts).seed ≤ b.length →
        save a = save b → observe p r a ts = observe p r b ts) ↔ capacity r ts ≤ slots := by
  constructor
  · rintro ⟨f,a,b⟩
    exact lower valid f _ a b
  · intro fits
    exact ⟨label r ts, fun _ lo => Nat.lt_of_lt_of_le (bound lo r) fits,
      fun _ _ a b => (exactLabel valid a b r).mpr⟩

end RCompress.LZ.Checkpoint.Variable
