import RCompress.Formats.Shared.Search.OperationClass

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

def omitted : Family → Nat
  | .fixed (.omitFirst k) | .fixed (.omitLast k) => k
  | _ => 0

theorem measure (f : Family) (n : Nat) : f.extent n = n-omitted f := by
  cases f with
  | fixed a => cases a <;> rfl
  | moving b => rfl

inductive Request where
  | miss
  | empty (last : Nat)
  | exact (base : Nat)
  deriving BEq, DecidableEq, Repr

def route (c : Class) (m : Nat) :=
  let a := c.lead.length+c.trail.length
  if m < a then Request.miss
  else if m = a then .empty (omitted c.family)
  else .exact (m-a+omitted c.family)

def Request.accepts (q : Request) (n : Nat) : Prop :=
  match q with
  | .miss => False
  | .empty last => n ≤ last
  | .exact base => n = base

instance (q : Request) (n : Nat) : Decidable (q.accepts n) := by
  cases q <;> unfold Request.accepts <;> infer_instance

theorem feasible (c : Class) (m n : Nat) :
    (route c m).accepts n ↔ c.extent n = m := by
  simp only [route,Class.extent,measure]
  split
  · simp [Request.accepts];omega
  split <;> simp only [Request.accepts] <;> omega

theorem exactLength (c : Class) (m n : Nat) :
    route c m = .exact n ↔ c.extent n = m ∧ 0 < c.family.extent n := by
  simp only [route,Class.extent,measure]
  split
  · simp;omega
  split <;> simp <;> omega

theorem evacuated (c : Class) (m n : Nat) :
    (route c m = .empty (omitted c.family) ∧ n ≤ omitted c.family) ↔
      c.extent n = m ∧ c.family.extent n = 0 := by
  simp only [route,Class.extent,measure]
  split
  · simp;omega
  split <;> simp <;> omega

theorem uniquePositive {c : Class} {m n k : Nat}
    (a : c.extent n = m) (b : c.extent k = m) (pos : 0 < c.family.extent n) :
    n = k := by
  rw [Class.extent,measure] at a b
  rw [measure] at pos
  omega

end Length

end RCompress.Shared.Search
