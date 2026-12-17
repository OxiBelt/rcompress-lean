import RCompress.Formats.Zlib.Preset.SameStoppingPoint

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

/-- Tariffs for one fixed trace and its candidates. The price of a
    failed attempt is included in the corresponding trial charge. -/
structure Fees where
  parse : Nat
  mark : Nat
  direct : Nat
  inspect : Nat
  keyByte : Nat
  restore : Nat

def Fees.old (p : Fees) (m : Count) := m.called*(p.parse+p.direct)

def Fees.setup (p : Fees) (m : Count) (width : Nat) :=
  p.parse + p.mark + m.positive*width*p.keyByte + reconstructions m.answer*p.restore

def Fees.projected (p : Fees) (m : Count) (width : Nat) :=
  p.setup m width + m.called*p.inspect

theorem threshold (p : Fees) (m : Count) (width : Nat) :
    p.projected m width < p.old m ↔
      p.setup m width < m.called*(p.parse+p.direct-p.inspect) := by
  rw [Fees.projected,Fees.old,Nat.mul_sub,Nat.lt_sub_iff_add_lt]

theorem never {p : Fees} (cost : p.parse+p.direct ≤ p.inspect) (m : Count) (width : Nat) :
    p.old m ≤ p.projected m width := by
  have le := Nat.mul_le_mul_left m.called cost
  exact Nat.le_trans le (Nat.le_add_left ..)

theorem zeroHit {α : Type} (f : α → Option Bytes) (xs : List α)
    (none : (measure f .absent xs).positive = 0) :
    (measure f .absent xs).answer = .absent := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none =>
      simp only [measure,reduceCtorEq,↓reduceIte,h,Answer.add,Option.isSome_none,
        Bool.toNat_false,Nat.add_zero] at none ⊢
      exact ih none
    | some y =>
      simp [measure,h] at none

theorem expansionLE {α : Type} (f : α → Option Bytes) (xs : List α) :
    let m := measure f .absent xs
    reconstructions m.answer ≤ m.positive := by
  by_cases zero : (measure f .absent xs).positive = 0
  · simp only [zeroHit f xs zero,reconstructions,Nat.zero_le]
  · cases h : (measure f .absent xs).answer <;> simp [reconstructions,h] <;> omega

theorem oneCandidate (t : Task) (m : Header) (k : Nat) (a : Image) :
    (measure (screening m k t) .absent [a]).called = 1 := rfl

end Project

end Catalogue

end RCompress.Zlib.Preset
