import RCompress.Prefix.FilledBid

namespace RCompress.PrefixCode.Bid

variable {b : Nat} {xs ys : List Nat}

theorem full_optimum (src : Source b xs) :
    (first b xs).gap = 0 ↔ ∀ rivals, PM.Kraft xs.length b rivals →
      PM.pathCost xs (first b xs).depths ≤ PM.pathCost xs rivals := by
  constructor
  · intro closed _ other
    exact (bound src).exact src.size (by rw [closed,Nat.mul_zero];exact Nat.two_pow_pos _) other
  · intro best
    have le := best _ (complete src).kraft
    exact Nat.eq_zero_of_not_pos (fun pos => Nat.not_lt_of_le le (strictly src pos))

theorem integral (src : Source b xs) :
    price b xs * (first b xs).gap < 2^b ↔ (first b xs).gap = 0 := by
  constructor
  · intro h
    exact (full_optimum src).mpr (fun _ rival => (bound src).exact src.size h rival)
  · intro h
    rw [h,Nat.mul_zero];exact Nat.two_pow_pos _

theorem error (src : Source b xs) (rival : PM.Kraft xs.length b ys) :
    PM.pathCost xs (build b xs) + (if (first b xs).gap = 0 then 0 else 1) <
      PM.pathCost xs ys + peak xs := by
  have small := first_near src rival
  split
  next => exact bounded src rival
  next h =>
    have := strictly src (Nat.pos_of_ne_zero h)
    omega

end RCompress.PrefixCode.Bid
