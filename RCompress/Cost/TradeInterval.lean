import RCompress.Cost.ExchangeLaw

namespace RCompress.Brotli.Retention
open Resize

def size (i : Nat) := 2^i - 16
def upper (n : Nat) := (n+16).log2

variable {p : Budget} {n i j a d b k : Nat}

theorem size_le : size i ≤ n ↔ i ≤ upper n := by
  rw [upper,Nat.le_log2 (by omega),size]
  omega

theorem le_size (lo : 10 ≤ i) : n ≤ size i ↔ exponent n ≤ i := by
  have room : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  rw [size,exponent]
  have := Nat.log2_lt (n := n+15) (k := i) (by omega)
  omega

theorem inverse (lo : 10 ≤ i) : upper (size i) = i := by
  have room : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  rw [upper,size,Nat.sub_add_cancel (by omega),Nat.log2_two_pow]

theorem compare (lo : 10 ≤ j) : size i ≤ size j ↔ i ≤ j := by rw [size_le,inverse lo]

theorem before (lo : 10 ≤ i) : size i < n ↔ i < exponent n := by
  rw [← Nat.not_le,le_size lo,Nat.not_le]

theorem rounded (n : Nat) : n ≤ size (exponent n) :=
  (le_size (Nat.le_max_left ..)).mpr (Nat.le_refl _)

theorem levelExact (lo : 10 ≤ i) : exponent (size i) = i := by
  apply Nat.le_antisymm ((le_size lo).mp (Nat.le_refl _))
  have small : 10 ≤ exponent (size i) := Nat.le_max_left ..
  exact (compare small).mp (rounded _)

def beginAt (p : Budget) := exponent p.window

def endAt (p : Budget) (a d : Nat) :=
  if p.movable then
    let last := a+p.credit d
    if p.plateau d then exponent last else upper last
  else beginAt p

def keep (p : Budget) (a d i : Nat) :=
  if p.movable then d-min (size i-a) (p.credit d) else p.base d

/-- There can be a policy cap below the first feasible exponent. -/
def Within (p : Budget) (a d cap i : Nat) :=
  beginAt p ≤ i ∧ i ≤ min cap (endAt p a d)

instance (p : Budget) (a d cap i : Nat) : Decidable (Within p a d cap i) := by
  unfold Within;infer_instance

theorem first_before (h : p.Valid (size i) d) (lo : 10 ≤ i) : beginAt p ≤ i :=
  (le_size lo).mp h.1

theorem movable_start (h : p.Valid (size i) d) (lo : 10 ≤ i) (on : p.movable) :
    beginAt p = i := by rw [beginAt,pinned_floor h on,levelExact lo]

theorem interval (h : p.Valid (size i) d) (lo : 10 ≤ i) :
    beginAt p ≤ endAt p (size i) d := by
  rw [endAt]
  split
  next on =>
    rw [movable_start h lo on]
    dsimp only
    split
    · by_cases lt : size i < size i + p.credit d
      · exact Nat.le_of_lt ((before lo).mp lt)
      · rw [show size i+p.credit d = size i by omega,levelExact lo]
        exact Nat.le_refl _
    · exact size_le.mp (Nat.le_add_right ..)
  next => exact Nat.le_refl _

end RCompress.Brotli.Retention
