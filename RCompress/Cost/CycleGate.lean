import RCompress.Cost.CycleCorollary

namespace RCompress.LZ.Rotate

/-- Decide strict improvement over a suffix commit. The ordinary
    distance branch uses neither division nor remainder. -/
def profitable (w d n : Nat) : Bool :=
  if d < w then w-d < n && w < 2*n
  else if d = w then 0 < n
  else if n < d then d-n < min w n
  else if d < 2*w then true
  else n%d < w || d-n%d < w

variable {w d n : Nat}

theorem ordinary (pos : 0 < d) (localData : d < w) :
    optimum w d n < min w n ↔ w-d < n ∧ w < 2*n := by
  rw [localBound pos localData]
  have bound := Nat.mod_lt n pos
  by_cases early : n < d
  · rw [Nat.mod_eq_of_lt early];omega
  · omega

theorem admitted (room : 0 < w) (pos : 0 < d) (n : Nat) :
    profitable w d n = true ↔ optimum w d n < min w n := by
  rw [profitable]
  split
  next small => simp [ordinary pos small]
  next high =>
    split
    next same => subst d;simp [fullDistance];omega
    next diff =>
      rw [external (by omega : w < d)]
      split
      next early =>
        rw [Nat.mod_eq_of_lt early,decide_eq_true_eq];omega
      next large =>
        have := Nat.mod_lt n pos
        split
        · simp only [true_iff];omega
        · simp only [Bool.or_eq_true,decide_eq_true_eq];omega

theorem tie (room : 0 < w) (pos : 0 < d) (same : profitable w d n = false) :
    optimum w d n = min w n := by
  have cost := inside w d n
  have profit := admitted room pos n
  rw [same] at profit;simp at profit;omega

end RCompress.LZ.Rotate
