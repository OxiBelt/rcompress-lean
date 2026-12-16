import RCompress.Formats.Brotli.Scalars.AbsoluteTarget

namespace RCompress.Brotli.Scalars

/-- Exact families of admissible 16-bit parameters. Reject has zero
    width, any has modulus one, and the other cases fix low bits. -/
inductive Mask where
  | reject
  | any
  | low7 (key : Fin 128)
  | low11 (key : Fin 2048)
  | only (key : Parameter)
  deriving BEq, Repr, DecidableEq

namespace Mask

def step : Mask → Nat
  | .reject => 0
  | .any => 1
  | .low7 _ => 128
  | .low11 _ => 2048
  | .only _ => 65536

def key : Mask → Nat
  | .low7 k => k.val
  | .low11 k => k.val
  | .only k => k.val
  | _ => 0

def Allows (a : Mask) (p : Parameter) := a ≠ reject ∧ p.val%a.step = a.key

instance (a : Mask) (p : Parameter) : Decidable (a.Allows p) := by unfold Allows;infer_instance

theorem top (p : Parameter) : any.Allows p := by simp [Allows,step,key,Nat.mod_one]

theorem bottom (p : Parameter) : ¬reject.Allows p := by simp [Allows]

theorem pinned (a p : Parameter) : (only a).Allows p ↔ p = a := by
  simp [Allows,step,key,Nat.mod_eq_of_lt p.isLt,Fin.ext_iff]

theorem width (a : Mask) : a.step ≤ 65536 := by cases a <;> simp [step]

theorem live {a : Mask} (h : a ≠ reject) :
    a.key < a.step ∧ Supported a.step := by
  cases a <;> simp [step,key,Supported] at *

theorem representable (a : Mask) : a.key < 65536 := by
  by_cases h : a = reject
  · subst a;decide
  · exact Nat.lt_of_lt_of_le (live h).1 (width a)

def first (a : Mask) : Parameter := ⟨a.key,representable a⟩

theorem accepts {a : Mask} (ok : a ≠ reject) : a.Allows a.first :=
  ⟨ok,Nat.mod_eq_of_lt (live ok).1⟩

theorem minimal {a : Mask} {p : Parameter} (ok : a.Allows p) : a.key ≤ p.val := by
  rw [← ok.2]
  exact Nat.mod_le _ _

end Mask

end RCompress.Brotli.Scalars
