import RCompress.Algorithms.CRCLadder

namespace RCompress.CRC

/-- Count applications of the 32-step reflected product.
    Byte shifts in multiplier synthesis are charged separately. -/
def links (q : Nat) : Nat :=
  if q ≤ 1 then 0 else links (q/2) + 2 + q%2
termination_by q
decreasing_by omega

def basic (q : Nat) : Nat :=
  if q = 0 then 0 else basic (q/2) + 2 + 2*(q%2)
termination_by q
decreasing_by omega

def work (d n : Nat) :=
  if n < d then levels n else
    levels d + links (n/d) + if n%d = 0 then 0 else levels (n%d) + 1

def naive (d n : Nat) :=
  if n < d then levels n else levels d + basic (n/d+1) + levels (n%d) + 1

theorem ladderCost (q : Nat) (pos : 0 < q) :
    links q + 3 ≤ 3*levels q := by
  rw [links,levels,ite_eq_right (by omega : ¬q=0)]
  split
  next => omega
  next =>
    have := ladderCost (q/2) (by omega)
    omega
termination_by q
decreasing_by omega

theorem sumCost (q : Nat) :
    2*levels q ≤ basic q ∧ basic q ≤ 4*levels q := by
  rw [basic,levels]
  split
  next => omega
  next =>
    have := sumCost (q/2)
    omega
termination_by q
decreasing_by omega

theorem headStart (q : Nat) (pos : 0 < q) : links q + 4 ≤ basic q := by
  rw [links,basic,ite_eq_right (by omega : ¬q = 0)]
  split
  next => rw [show q = 1 by omega];decide +kernel
  next =>
    have := headStart (q/2) (by omega)
    omega
termination_by q
decreasing_by omega

/-- The carry when incrementing q can make a longer addition chain
    less expensive. One bit of length buys at most one product. -/
theorem carryCost (q : Nat) (pos : 0 < q) :
    links q + 7 ≤ basic (q+1) + levels q := by
  rw [links]
  split
  next => rw [show q = 1 by omega];decide +kernel
  next =>
    rw [basic,ite_eq_right (by omega : ¬q+1 = 0),
      levels,ite_eq_right (by omega : ¬q = 0)]
    by_cases odd : q%2 = 1
    · rw [show (q+1)/2 = q/2+1 by omega]
      have := carryCost (q/2) (by omega)
      omega
    · have := headStart (q/2) (by omega)
      rw [show (q+1)/2 = q/2 by omega]
      omega
termination_by q
decreasing_by omega

theorem through (q : Nat) (pos : 0 < q) (limit : q ≤ 129) :
    links q ≤ basic (q+1) := by
  by_cases small : q < 128
  · have := (levels_iff q 7).mpr small
    have := carryCost q pos
    omega
  · have cases : q = 128 ∨ q = 129 := by omega
    rcases cases with rfl|rfl <;> decide +kernel

theorem across (q : Nat) (pos : 0 < q) (limit : q ≤ 258) :
    links q ≤ basic (q+1)+1 := by
  by_cases small : q < 256
  · have := (levels_iff q 8).mpr small
    have := carryCost q pos
    omega
  · have cases : q = 256 ∨ q = 257 ∨ q = 258 := by omega
    rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem prefers {d n : Nat} (pos : 0 < d) (limit : n ≤ 258) :
    work d n ≤ naive d n := by
  rw [work,naive]
  split
  next => exact Nat.le_refl _
  next ge =>
    have yes := Nat.div_pos (Nat.le_of_not_gt ge) pos
    by_cases one : d = 1
    · subst d
      have := across _ yes (by omega)
      simp only [Nat.mod_one,↓reduceIte]
      omega
    · have h := Nat.div_le_div_left (show 2 ≤ d by omega) (show 0 < 2 by omega) (a := n)
      have := through _ yes (by omega)
      split <;> omega

theorem reversal : work 2 511 = 25 ∧ naive 2 511 = 24 := by decide +kernel

end RCompress.CRC
