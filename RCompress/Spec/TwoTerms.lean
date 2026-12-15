import Std

namespace RCompress.Deflate.Describe.Line

/-- Remaining capacity need after subtracting the maximum of fixed
    commands. Remaining room after subtracting their minimum. -/
structure Row where
  need : Nat
  room : Nat
  span : Nat
  direct : Nat
  repeatFee : Nat
  deriving Repr

structure Pick where
  singles : Nat
  repeats : Nat
  deriving Repr, BEq, DecidableEq

def Fits (a : Row) (z : Pick) :=
  a.need ≤ z.singles + a.span*z.repeats ∧ z.singles + 3*z.repeats ≤ a.room ∧
  (z.singles = 0 ∨ 0 < a.direct) ∧ (z.repeats = 0 ∨ 0 < a.repeatFee)

instance (a : Row) (z : Pick) : Decidable (Fits a z) := by unfold Fits;infer_instance

def charge (a : Row) (z : Pick) := z.singles*a.direct + z.repeats*a.repeatFee

def narrow (a : Row) (k : Nat) := Pick.mk (a.need-a.span*k) k
def whole (a : Row) := a.need / a.span
def ceiling (a : Row) := whole a + (if a.need % a.span = 0 then 0 else 1)

variable {a : Row} {z : Pick}

theorem trim (ok : Fits a z) :
    Fits a (narrow a z.repeats) ∧ charge a (narrow a z.repeats) ≤ charge a z := by
  have low : a.need-a.span*z.repeats ≤ z.singles := by have := ok.1;omega
  refine ⟨?_,Nat.add_le_add_right (Nat.mul_le_mul_right _ low) _⟩
  simp only [Fits,narrow] at ok ⊢;omega

theorem exact (a : Row) : a.need % a.span + a.span * whole a = a.need :=
  Nat.mod_add_div _ _

theorem ends (wide : 3 ≤ a.span) :
    a.span*whole a ≤ a.need ∧ a.need < a.span*(whole a+1) := by
  have le := exact a
  have rem := Nat.mod_lt a.need (by omega : 0 < a.span)
  rw [Nat.mul_add,Nat.mul_one];omega

theorem upper (wide : 3 ≤ a.span) :
    a.need ≤ a.span*ceiling a := by
  unfold ceiling
  have h := exact a
  split
  next divisible => rw [Nat.add_zero];omega
  next => exact Nat.le_of_lt (ends wide).2

theorem below (wide : 3 ≤ a.span) {k : Nat} (h : a.need ≤ a.span*k) :
    ceiling a ≤ k := by
  by_cases le : whole a < k
  · unfold ceiling;split <;> omega
  · have small := Nat.mul_le_mul_left a.span (Nat.le_of_not_gt le)
    have := exact a
    have eq : a.span*k = a.span*whole a := by omega
    have same := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a.span) eq
    unfold ceiling
    split <;> omega

theorem over (wide : 3 ≤ a.span) {k : Nat} (h : a.span*k < a.need) :
    k ≤ whole a := by
  apply Nat.le_of_not_gt
  intro larger
  have := Nat.mul_le_mul_left a.span (show whole a+1 ≤ k from larger)
  have := (ends wide).2
  omega

end RCompress.Deflate.Describe.Line
