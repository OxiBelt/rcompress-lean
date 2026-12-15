import RCompress.Algorithms.ZeroPrices

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic

/-- d direct commands, r of 16, s of 17, t of 18. -/
structure Counts where
  d : Nat
  r : Nat
  s : Nat
  t : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Counts.least (c : Counts) := c.d + 3*c.r + 3*c.s + 11*c.t
def Counts.most (c : Counts) := c.d + 6*c.r + 10*c.s + 138*c.t
def Counts.calls (c : Counts) := c.d + c.r + c.s + c.t

def prior (w : Nat) (seed : Bool) := if seed then some w else none

def bill (p : Prices) (w : Nat) (c : Counts) :=
  c.d * p w + c.r * (p 16 + 2) + c.s * (p 17 + 3) + c.t * (p 18 + 7)

def Legal (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts) :=
  c.least ≤ n ∧ n ≤ c.most ∧ (seed = true ∨ c.r = 0 ∨ 0 < c.d+c.s+c.t) ∧
    (w = 0 ∨ c.s+c.t = 0) ∧
    (c.d = 0 ∨ 0 < p w) ∧ (c.r = 0 ∨ 0 < p 16) ∧
    (c.s = 0 ∨ 0 < p 17) ∧ (c.t = 0 ∨ 0 < p 18)

instance (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts) :
    Decidable (Legal p w seed n c) := by unfold Legal;infer_instance

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem compressed (ok : Legal p w seed n c) :
    c.calls ≤ n ∧ n ≤ 138*c.calls := by
  obtain ⟨low,high,_⟩ := ok
  unfold Counts.least at low
  unfold Counts.most at high
  unfold Counts.calls;omega

theorem zero (p : Prices) (w : Nat) (seed : Bool) :
    Legal p w seed 0 ⟨0,0,0,0⟩ := by simp [Legal,Counts.least,Counts.most]

theorem empty (ok : Legal p w seed 0 c) : c = ⟨0,0,0,0⟩ := by
  cases c
  have := (compressed ok).1
  simp [Counts.calls] at this
  grind

end RCompress.Deflate.Describe.Number
