import RCompress.Formats.Brotli.Snapshots.Order.ActivationCount

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

structure Rates where
  test : Nat
  clear : Nat
  bump : Nat
  branch : Nat
  merge : Nat
  fetch : Nat
  deriving Repr

/- Differences in reward construction and access for t complete searches.
    Prefix cardinalities and the order search are common to the two choices. -/
namespace Rates

def direct (r : Rates) (n t : Nat) := t * lookups n * r.test
def fixed (r : Rates) (n t : Nat) :=
  2^n*r.clear + n*2^n*r.branch + n*2^n/2*r.merge + t*lookups n*r.fetch

def scan (r : Rates) (n t b : Nat) := b*r.direct n t
def grid (r : Rates) (n t b : Nat) := r.fixed n t + b*r.bump

def first (r : Rates) (n t : Nat) : Option Nat :=
  if r.bump < r.direct n t then some (r.fixed n t/(r.direct n t-r.bump)+1)
  else none

theorem charge (r : Rates) (n t b : Nat) :
    r.grid n t b = 2^n*r.clear + n*2^n*r.branch + additions n*r.merge +
      t*queries n*r.fetch + b*r.bump ∧ r.scan n t b = b*(t*queries n*r.test) := by
  simp [grid,scan,fixed,direct,estimate,exactQueries]

theorem advantage (r : Rates) (n t b : Nat) :
    r.grid n t b < r.scan n t b ↔ ∃ k, r.first n t = some k ∧ k ≤ b := by
  rw [first,grid,scan]
  split
  next h =>
    simp only [Option.some.injEq,exists_eq_left']
    have pos : 0 < r.direct n t - r.bump := Nat.sub_pos_of_lt h
    rw [←Nat.lt_sub_iff_add_lt,←Nat.mul_sub,←Nat.div_lt_iff_lt_mul pos]
    omega
  next h =>
    have le := Nat.mul_le_mul_left b (Nat.le_of_not_gt h)
    constructor
    · intro lt;exfalso;omega
    · rintro ⟨_,e,_⟩;cases e

theorem noGain (r : Rates) (n t : Nat) :
    r.first n t = none ↔ ∀ b, r.scan n t b ≤ r.grid n t b := by
  constructor
  · intro no b
    exact Nat.le_of_not_gt (fun win => by
      obtain ⟨_,eq,_⟩ := (advantage ..).mp win
      rw [no] at eq
      contradiction)
  · intro all
    cases h : r.first n t with
    | none => rfl
    | some k => exact False.elim (Nat.not_lt_of_ge (all k)
        ((advantage ..).mpr ⟨k,h,Nat.le_refl _⟩))

end Rates

def units : Rates := ⟨1,1,1,1,1,1⟩

theorem crossings :
    units.first 15 1 = some 99 ∧ units.first 15 4 = some 26 ∧
    units.first 1 1 = none := by decide +kernel

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
