import RCompress.Formats.Zstd.Repeat

namespace RCompress.Zstd.Backward

/-- One optional equality per incoming repeat slot. -/
structure Cube where
  first : Option Nat
  second : Option Nat
  third : Option Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def any : Cube := ⟨none,none,none⟩

def fits (q : Option Nat) (x : Nat) := q = none ∨ q = some x

instance (q : Option Nat) (x : Nat) : Decidable (fits q x) := by unfold fits;infer_instance

def Cube.Holds (q : Cube) (r : Repeats) :=
  fits q.first r.first ∧ fits q.second r.second ∧ fits q.third r.third

instance (q : Cube) (r : Repeats) : Decidable (q.Holds r) := by
  unfold Cube.Holds;infer_instance

abbrev Need := Option Cube

def accepts (q : Need) (r : Repeats) : Prop :=
  match q with | none => False | some a => a.Holds r

instance (q : Need) (r : Repeats) : Decidable (accepts q r) := by
  cases q <;> unfold accepts <;> infer_instance

def Cube.fill (q : Cube) (d : Nat) : Repeats :=
  ⟨q.first.getD d,q.second.getD d,q.third.getD d⟩

theorem inserted (q : Option Nat) (d : Nat) : fits q (q.getD d) := by
  cases q <;> simp [fits]

theorem any_ok (r : Repeats) : any.Holds r := ⟨.inl rfl,.inl rfl,.inl rfl⟩

theorem Cube.model (q : Cube) (d : Nat) : q.Holds (q.fill d) :=
  ⟨inserted ..,inserted ..,inserted ..⟩

theorem live (q : Need) : (∃ r, accepts q r) ↔ q.isSome := by
  cases q with
  | none => simp [accepts]
  | some c => exact iff_of_true ⟨_,c.model 1⟩ rfl

end RCompress.Zstd.Backward
