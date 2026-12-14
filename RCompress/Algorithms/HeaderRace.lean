import Std

namespace RCompress.Deflate.Race

structure Price where
  strict : Nat
  normal : Nat
  merged : Nat
  deriving Repr

inductive Path where
  | strict
  | normal
  | merged
  deriving Repr, BEq, DecidableEq

def octets (n : Nat) := (n+7)/8

def ordinary (p : Price) (x : Nat) :=
  if octets (p.normal+x) < octets (p.strict+x) then Path.normal else .strict

def wins (p : Price) (x y : Nat) :=
  p.merged+y < p.normal+x ∧ octets (p.merged+y) < octets (p.strict+x)

instance (p : Price) (x y : Nat) : Decidable (wins p x y) := by unfold wins; infer_instance

def select (p : Price) (x y : Nat) := if wins p x y then Path.merged else ordinary p x

theorem output (p : Price) (x y : Nat) : select p x y = .merged ↔ wins p x y := by
  unfold select ordinary
  split
  next h => simp [h]
  next h => split <;> simp [h]

theorem monotone {p : Price} {x y u v : Nat} (le : x ≤ u) (less : v ≤ y)
    (win : wins p x y) : wins p u v := by
  unfold wins octets at *
  omega

def order (p : Price) (floorX floorY : Nat) (first : Bool) (x y : Nat) :=
  if first then
    if wins p floorX y then (Path.merged,1) else (select p x y,2)
  else
    if wins p x floorY then (select p x y,2) else (ordinary p x,1)

variable {p : Price} {floorX floorY x y : Nat}

theorem valid (first : Bool) (p : Price) (a : floorX ≤ x) (b : floorY ≤ y) :
    (order p floorX floorY first x y).1 = select p x y := by
  cases first with
  | true =>
    simp only [order,↓reduceIte]
    split
    next win => exact (output p x y).mpr (monotone a (Nat.le_refl _) win) |>.symm
    next => rfl
  | false =>
    simp only [order,Bool.false_eq_true,↓reduceIte]
    split
    next => rfl
    next no => exact (ite_eq_right (fun win => no (monotone (Nat.le_refl _) b win)) :
      (if wins p x y then Path.merged else ordinary p x) = _).symm

end RCompress.Deflate.Race
