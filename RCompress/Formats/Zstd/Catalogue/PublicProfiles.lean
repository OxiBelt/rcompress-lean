import RCompress.Formats.Zstd.Catalogue.SourceFormat

namespace RCompress.Zstd.Catalogue

inductive Scope where
  | localUse
  | assigned
  | strict
  deriving Repr,BEq,DecidableEq

/-- The assignment callback associates a number with one exact source.
    Its truth as an external registration is an application premise. -/
structure Contract where
  window : Nat
  rule : WindowRule
  scope : Scope := .localUse
  assignment : Nat → Option Source := fun _ => none

def Reserved (id : Nat) := 0 < id ∧ (id ≤ 32767 ∨ 2^31 ≤ id)
instance (id : Nat) : Decidable (Reserved id) := by unfold Reserved;infer_instance

def Authorizes (c : Contract) (id : Nat) (src : Source) : Prop :=
  ¬Reserved id ∨ c.scope = .localUse ∨ (c.scope = .assigned ∧ c.assignment id = some src)

def approval (c : Contract) (id : Nat) (src : Source) :=
  if Reserved id then
    match c.scope with
    | .localUse => true
    | .strict => false
    | .assigned => decide (c.assignment id = some src)
  else true

theorem approvalEq (c : Contract) (id : Nat) (src : Source) :
    approval c id src ↔ Authorizes c id src := by
  by_cases protectedId : Reserved id
  · cases which : c.scope <;> simp [approval,Authorizes,protectedId,which]
  · simp [approval,Authorizes,protectedId]

theorem tiers (id : Nat) :
    ¬ Reserved id ↔ id = 0 ∨ 32767 < id ∧ id < 2^31 := by unfold Reserved;omega

theorem assignedUnique {c : Contract} {id : Nat} {a b : Source}
    (scope : c.scope = .assigned) (high : Reserved id)
    (one : Authorizes c id a) (two : Authorizes c id b) : a = b := by
  simp only [Authorizes,scope,high] at one two
  grind

theorem publicOrder (c : Contract) (id : Nat) (src : Source) :
    (Authorizes {c with scope := .strict} id src →
      Authorizes {c with scope := .assigned} id src) ∧
    Authorizes {c with scope := .localUse} id src := by
  simp [Authorizes]
  exact Or.inl

end RCompress.Zstd.Catalogue
