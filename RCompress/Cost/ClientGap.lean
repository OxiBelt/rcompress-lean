import RCompress.Cost.GapMinimum
import RCompress.Cost.TradeInterval

namespace RCompress.Brotli.Common
open Retention Resize

/-- A rigid increase is possible if and only if rounding leaves
    the proposed byte count unchanged. -/
theorem unchanged {i c : Nat} (lo : 10 ≤ i) :
    Gap i c ↔ size (exponent (size i+c)) = size i+c := by
  have base : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  constructor
  · rintro ⟨j,eq⟩
    have le : i ≤ j := by
      by_cases higher : j < i
      · have power := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i from higher)
        have pos := Nat.two_pow_pos j
        rw [Nat.pow_succ] at power;omega
      · omega
    have value : size i+c = size j := by unfold size;omega
    rw [value,levelExact (Nat.le_trans lo le)]
  · intro eq
    let j := exponent (size i+c)
    have enough : 1024 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 10 ≤ j from Nat.le_max_left ..)
    refine ⟨j,?_⟩
    change size j = _ at eq
    unfold size at eq;omega

theorem rigid {i j c : Nat} (lo : 10 ≤ i) (high : 10 ≤ j)
    (eq : size j = size i+c) : Gap i c := by
  rw [unchanged lo,← eq,levelExact high]

structure Client where
  initial : Nat
  cap : Nat
  budget : Budget
  deriving Repr, DecidableEq, Inhabited

namespace Client

def Valid (d : Nat) (x : Client) :=
  10 ≤ x.initial ∧ x.initial ≤ x.cap ∧ x.cap ≤ 62 ∧
    x.budget.Valid (size x.initial) d

def Feasible (x : Client) (d c j : Nat) :=
  c ≤ d ∧ 10 ≤ j ∧ j ≤ x.cap ∧ x.budget.Fits (size x.initial) d (size j) (d-c)

def Has (x : Client) (d c : Nat) := ∃ j, x.Feasible d c j

def noWords (x : Client) : Bool := decide (x.budget.words = .absent)

def choose (x : Client) (c : Nat) :=
  if c = 0 ∨ x.noWords then beginAt x.budget
  else exponent (size x.initial+c)

variable {d c j : Nat} {x : Client}

theorem existing (ok : x.Valid d) (le : c ≤ d)
    (enough : x.budget.retained ≤ d-c)
    (plain : c = 0 ∨ x.budget.words = .absent) :
    x.Feasible d c (beginAt x.budget) := by
  have valid := ok.2.2.2
  have level : 10 ≤ beginAt x.budget := Nat.le_max_left ..
  have hi := first_before valid ok.1
  have width : size (beginAt x.budget) ≤ size x.initial := (Retention.compare ok.1).mpr hi
  have yes := (down valid (rounded x.budget.window) width).2
  refine ⟨le,level,Nat.le_trans hi ok.2.1,?_⟩
  obtain ⟨win,_,pin,word⟩ := yes
  refine ⟨win,enough,pin,?_⟩
  rcases plain with rfl|no
  · cases h : x.budget.words <;> simp [Words.Fits,Nat.sub_eq_zero_of_le width]
  · rw [no];trivial

theorem zero (ok : x.Valid d) : x.Has d 0 :=
  ⟨_,existing ok (Nat.zero_le _) ok.2.2.2.2.1 (.inl rfl)⟩

theorem minimum (yes : x.Feasible d c j) : x.choose c ≤ j := by
  rw [choose]
  split
  · exact (le_size yes.2.1).mp yes.2.2.2.1
  next changed =>
    have positive : 0 < c := Nat.pos_of_ne_zero (fun h => changed (.inl h))
    have word : x.budget.words ≠ .absent :=
      fun eq => changed (.inr (by simp [noWords,eq]))
    obtain ⟨bound,_,_,_,_,field⟩ := yes
    rw [← le_size (by assumption)]
    cases eq : x.budget.words <;> simp [eq,Words.Fits] at field word <;> omega

end Client
end RCompress.Brotli.Common
