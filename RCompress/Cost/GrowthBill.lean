import RCompress.Prefix.GrowTable
import RCompress.Cost.SliceSize

namespace RCompress.PrefixCode.Threshold.Slice

/-- Logical queries of already available later rows. Arithmetic
    answers count as queries. The optional previous-band read is
    charged separately. -/
def steps (p b : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    let m := min b (2*p)
    if m = 0 then 0 else 1 + steps m (b-m) r

def capacity (p t : Nat) := 2*p*(2^t-1)

theorem double (p t : Nat) : capacity p (t+1) = 2*p + capacity (2*p) t := by
  have pos := Nat.two_pow_pos t
  have eq : 2^(t+1)-1 = 1 + 2*(2^t-1) := by rw [Nat.pow_succ]; omega
  rw [capacity,capacity,eq,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,
    Nat.mul_comm (2*p) 2]

theorem step_limit (p b r t : Nat) :
    steps p b r ≤ t ↔ r ≤ t ∨ p = 0 ∨ b ≤ capacity p t := by
  induction r generalizing p b t with
  | zero => simp [steps]
  | succ r ih =>
    simp only [steps]
    split
    next none =>
      have nz : p = 0 ∨ b = 0 := by omega
      omega
    next more =>
      cases t with
      | zero => rw [show capacity p 0 = 0 by simp [capacity]]; omega
      | succ t =>
        rw [Nat.add_comm 1,Nat.succ_le_succ_iff,ih,double]
        by_cases small : b ≤ 2*p
        · rw [Nat.min_eq_left small]; omega
        · rw [Nat.min_eq_right (by omega : 2*p ≤ b)]
          omega

theorem steps_bound (p b r : Nat) : steps p b r ≤ r :=
  (step_limit ..).mpr (.inl (Nat.le_refl _))

def charged (f : Oracle) (j p b : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 =>
    let m := min b (2*p)
    if m = 0 then (1,0)
    else
      let later := charged f (j+1) m (b-m) r
      (f j b m + later.1,1+later.2)

theorem account (f : Oracle) (j p b r : Nat) :
    charged f j p b r = (finish f j p b r,steps p b r) := by
  induction r generalizing j p b with
  | zero => rfl
  | succ r ih => simp only [charged,finish,steps,ih]; split <;> rfl

def calls (B j x : Nat) :=
  ((List.range (span B j x)).map fun i =>
    let b := lo B j x + i
    steps (x-1) (b-(x-1)) (9-j)).sum

def rowCalls (B j : Nat) :=
  ((List.range (ceiling j-1)).map (fun i => calls B j (i+2))).sum

def totalCalls (B : Nat) := ((List.range 8).map (rowCalls B)).sum

def rowBound (B j : Nat) := countRow B j * (9-j)
def boundAll (B : Nat) := ((List.range 8).map (rowBound B)).sum

theorem bill_le (B : Nat) : totalCalls B ≤ boundAll B := by
  have sub (is : List Nat) (f g : Nat → Nat) (le : ∀ i, f i ≤ g i) :
      (is.map f).sum ≤ (is.map g).sum := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih => exact Nat.add_le_add (le i) ih
  have weights (is : List Nat) (f g : Nat → Nat) (scale : Nat)
      (le : ∀ i, f i ≤ g i * scale) :
      (is.map f).sum ≤ (is.map g).sum * scale := by
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (le i) ih
  apply sub
  intro j
  rw [rowCalls,rowBound,countRow]
  apply weights
  intro i
  rw [calls]
  generalize lo B j (i+2) = a
  generalize span B j (i+2) = n
  conv => rhs; lhs; rw [← List.length_range (n := n)]
  generalize List.range n = is
  induction is with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*(9-j)) (9-j)]
    exact Nat.add_le_add (steps_bound ..) ih

theorem budgets : boundAll 254 = 64334 ∧ boundAll 127 = 28940 := by
  decide +kernel

end RCompress.PrefixCode.Threshold.Slice
