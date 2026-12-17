import RCompress.Formats.Shared.Search.Share.CreditDirection

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

/-- A low aggregate can only return to a strict advantage if at
    least one term can rise. Beyond the first query that forces a tie. -/
theorem exceptional {w t q r : Nat} (step : q ≤ r) (several : 2 ≤ q)
    (low : advantage w t q ≤ w) (rise : advantage w t q < advantage w t r) :
    w = 2 ∧ t = 1 ∧ q = 2 ∧ advantage w t q = w := by
  obtain ⟨width,pop,form⟩ := scanTerm step (by omega) low rise
  have one := Nat.mul_le_mul_left (w-1) pop
  have two := Nat.mul_le_mul_left ((w-1)*t) several
  have eq : w = 2 := by omega
  subst w
  simp only [Nat.reduceSub,Nat.one_mul] at form two
  have single : t = 1 := by omega
  subst t
  simp only [Nat.one_mul] at form
  omega

structure RowLoad where
  rows : Nat
  requests : Nat
  deriving DecidableEq, BEq, Repr

def amount (w k : Nat) (a : RowLoad) := advantage w a.rows (a.requests*k)

def surplus (w : Nat) (load : List RowLoad) (k : Nat) :=
  (load.map (amount w k)).sum

theorem oneRose {w k r : Nat} {load : List RowLoad}
    (rise : surplus w load k < surplus w load r) :
    ∃ a ∈ load, amount w k a ≤ surplus w load k ∧ amount w k a < amount w r a := by
  unfold surplus at *
  induction load with
  | nil => exact (Nat.lt_irrefl _ rise).elim
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons] at rise ⊢
    by_cases h : amount w k a < amount w r a
    · exact ⟨a,List.mem_cons_self,Nat.le_add_right ..,h⟩
    obtain ⟨x,mem,le,lt⟩ := ih (by omega)
    exact ⟨x,List.mem_cons_of_mem _ mem,by omega,lt⟩

theorem limited {w k r : Nat} {a : RowLoad} (step : k ≤ r) (mid : 2 ≤ k)
    (low : amount w k a ≤ w) (rise : amount w k a < amount w r a) :
    w = 2 ∧ a = ⟨1,1⟩ ∧ k = 2 ∧ amount w k a = w := by
  obtain ⟨t,q⟩ := a
  change advantage w t (q*k) < advantage w t (q*r) at rise
  have positive : 0 < q := by
    by_cases no : q = 0
    · simp [no] at rise
    omega
  have atLeast := Nat.mul_le_mul_right k positive
  have many := Nat.mul_le_mul_left q mid
  obtain ⟨width,ranks,queries,price⟩ := exceptional (Nat.mul_le_mul_left q step)
    (by omega) low rise
  have one : q = 1 := by omega
  change t = 1 at ranks
  exact ⟨width,by rw [ranks,one],by omega,price⟩

end Pricing

end RCompress.Shared.Search.Share
