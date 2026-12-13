import RCompress.Core.RingEnd

namespace RCompress.LZ.Rotate

variable {w d n : Nat}

/-- Short-copy barrier. A full-distance rotation is exceptional. -/
theorem half (pos : 0 < d) (diff : d ≠ w) (short : 2*n ≤ w) :
    optimum w d n = n := by
  have low := Nat.mod_le n d
  rw [optimum,ite_eq_right diff,forward,backward]
  by_cases small : n < d
  · rw [Nat.mod_eq_of_lt small];omega
  · omega

theorem fullDistance (w n : Nat) : optimum w w n = 0 := by simp [optimum]

theorem prefixOnly (diff : d ≠ w) (early : n < d) :
    optimum w d n = min w (min n (max w d - n)) := by
  rw [optimum,ite_eq_right diff,forward,backward,Nat.mod_eq_of_lt early]
  omega

theorem localBound (pos : 0 < d) (closer : d < w) (n : Nat) :
    optimum w d n = min n (max (w-d) (min (n%d) (w-n%d))) := by
  have high := Nat.mod_lt n pos
  rw [optimum,ite_eq_right (by omega : d ≠ w),forward,backward]
  omega

theorem external (greater : w < d) (n : Nat) :
    optimum w d n = min w (min (n%d) (d-n%d)) := by
  have := Nat.mod_le n d
  rw [optimum,ite_eq_right (by omega : d ≠ w),forward,backward]
  omega

theorem inside (w d n : Nat) :
    optimum w d n ≤ min w n := by
  unfold optimum forward;split <;> omega

theorem fixedSmall (n d : Nat) (length : n ≤ 258) (dist : 0 < d) :
    optimum 32768 d n = if d = 32768 then 0 else n := by
  split
  next same => subst d;apply fullDistance
  next diff => apply half dist diff;omega

theorem blockSmall (w n d : Nat) (large : 262144 ≤ w) (length : n ≤ 131072) (dist : 0 < d) :
    optimum w d n = if d = w then 0 else n := by
  split
  next same => subst d;apply fullDistance
  next diff => apply half dist diff;omega

end RCompress.LZ.Rotate
