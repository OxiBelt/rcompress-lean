import RCompress.Algorithms.Checkpoint.Variable.FailureClasses

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def extra (d : Nat) := if d = 0 then 0 else 1

def total (p : Limits) (r k : Nat) (ts : List Token) :=
  match decideAll p k ts with
  | .reject => 1
  | .credit d => 1+extra d
  | .allow d => capacity (min r p.window) ts + extra d

def rank (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :=
  match decideAll p k ts with
  | .reject => 0
  | .credit d => if d ≤ h.length then 0 else 1
  | .allow d => if d ≤ h.length then label (min r p.window) ts h
                 else capacity (min r p.window) ts

theorem fits (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    rank p r k ts h < total p r k ts := by
  rw [rank,total]
  cases hit : decideAll p k ts with
  | reject => exact Nat.zero_lt_succ 0
  | credit d =>
    dsimp only [extra]
    split <;> split <;> omega
  | allow d =>
    dsimp only
    split
    next good =>
      rw [(consequence hit).2.2] at good
      exact Nat.lt_of_lt_of_le (bound good _) (Nat.le_add_right ..)
    next bad =>
      rw [extra,ite_eq_right (by omega : ¬d = 0)]
      omega

theorem rankEq (p : Limits) (r k : Nat) (ts : List Token) (h g : Bytes) :
    stream p r h k ts = stream p r g k ts ↔ rank p r k ts h = rank p r k ts g := by
  rw [rank,rank]
  cases hit : decideAll p k ts with
  | reject => rw [rejectEq hit,rejectEq hit];simp
  | credit d =>
    rw [creditEq hit,creditEq hit]
    dsimp only
    split <;> split <;> simp_all
  | allow d =>
    dsimp only
    by_cases a : d ≤ h.length
    · rw [ite_eq_left a]
      by_cases b : d ≤ g.length
      · rw [ite_eq_left b,admittedEq hit a b]
      · have lt := bound (show (Credit.bill ts).seed ≤ h.length by rwa [← (consequence hit).2.2])
          (min r p.window)
        exact iff_of_false (Ne.symm (apart hit (Nat.lt_of_not_ge b) a r))
          (by rw [ite_eq_right b];omega)
    · rw [ite_eq_right a]
      by_cases b : d ≤ g.length
      · have lt := bound (show (Credit.bill ts).seed ≤ g.length by rwa [← (consequence hit).2.2])
          (min r p.window)
        exact iff_of_false (apart hit (Nat.lt_of_not_ge a) b r) (by rw [ite_eq_left b];omega)
      · rw [ite_eq_right b,shortEq hit (Nat.lt_of_not_ge a),shortEq hit (Nat.lt_of_not_ge b)]
        simp

end RCompress.LZ.Checkpoint.Variable
