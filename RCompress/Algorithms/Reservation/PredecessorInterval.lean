import RCompress.Algorithms.Reservation.ScanAccounting

namespace RCompress.LZ.Reservation

namespace Plan

variable {p : Budget} {x y z : Nat} {xs ys : List Nat}

theorem least (best : Best p y (y::xs)) : Skipped p y 0 (top xs) := by
  rintro i _ lt ⟨zs,valid,can⟩
  have cheap := best.2 _ (more valid can)
  rw [List.sum_cons,List.sum_cons] at cheap
  have low := (cut (parentBest best).1 (Nat.le_of_lt lt)).2
  have yes := (cut (parentBest best).1 (Nat.le_of_lt lt)).1
  have alt := more yes (monotone can (by omega))
  have improved := best.2 _ alt
  rw [List.sum_cons,List.sum_cons] at improved
  omega

/-- Once a predecessor wins, the entire suffix through its own
    affordability limit has exactly the same optimal history. -/
theorem interval (best : Best p y (y::xs)) (le : y ≤ z) :
    Best p z (z::xs) ↔ z ≤ reach p (top xs) xs.sum := by
  constructor
  · intro later
    exact (affordable.mp (prior later.1).2).2
  · intro upper
    have before := (prior best.1).2.1
    have skipped := (least best).later (Nat.le_of_lt before) le
    exact earliest (parentBest best) (affordable.mpr ⟨by omega,upper⟩)
      (fun i => skipped i (Nat.zero_le _))

theorem increasingParent (a : Best p y (y::xs)) (b : Best p z (z::ys)) (le : y ≤ z) :
    top xs ≤ top ys := by
  apply Nat.le_of_not_gt
  intro lt
  have lo := (prior a.1).2.1
  have ⟨valid,edge⟩ := prior b.1
  exact least a _ (Nat.zero_le _) lt ⟨ys,valid,truncate edge le (by omega)⟩

theorem cross (a : Best p y (y::xs)) (b : Best p z (z::ys)) (le : y ≤ z) :
    reach p (top xs) xs.sum < z ↔ top xs < top ys := by
  constructor
  · intro out
    have low := increasingParent a b le
    by_cases eq : top xs = top ys
    · have prev := parentBest a
      rw [eq] at prev
      have same := unique prev (parentBest b)
      have inside := (interval a le).mp (by rwa [same])
      omega
    omega
  · intro lt
    apply Nat.lt_of_not_ge
    intro upper
    have := uniqueParent ((interval a le).mpr upper) b
    omega

end Plan

end RCompress.LZ.Reservation
