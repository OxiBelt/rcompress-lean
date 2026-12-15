import RCompress.Cost.MarginalLoss

namespace RCompress.PrefixCode.Bid
open Dual

variable {b p : Nat} {xs ys : List Nat} {v : Assignment}

theorem Bounded.feasible (ok : Bounded b xs p v) : PM.Kraft xs.length b v.depths :=
  ⟨ok.chosen.shape.1,fun _ h => (ok.chosen.shape.2 _ h).2,
    Nat.le_trans (Nat.le_add_right _ v.gap) (Nat.le_of_eq ok.mass)⟩

theorem Bounded.gapBound (ok : Bounded b xs p v) (many : 2 ≤ xs.length)
    (rival : PM.Kraft xs.length b ys) :
    2^b * PM.pathCost xs v.depths ≤ 2^b * PM.pathCost xs ys + p*v.gap := by
  have h := ok.chosen.lower rival.size (fun _ mem => ⟨rival.positive many mem,rival.depth _ mem⟩)
  have upper := Nat.mul_le_mul_left p rival.space
  have full := congrArg (p * ·) ok.mass
  rw [Nat.mul_add] at full
  omega

theorem Bounded.near (ok : Bounded b xs p v) (many : 2 ≤ xs.length)
    (rival : PM.Kraft xs.length b ys) :
    PM.pathCost xs v.depths < PM.pathCost xs ys + peak xs := by
  have h := ok.gapBound many rival
  apply Nat.lt_of_mul_lt_mul_left (a := 2^b)
  rw [Nat.mul_add]
  exact Nat.lt_of_le_of_lt h (Nat.add_lt_add_left ok.regret _)

theorem Bounded.exact (ok : Bounded b xs p v) (many : 2 ≤ xs.length)
    (tiny : p*v.gap < 2^b) (rival : PM.Kraft xs.length b ys) :
    PM.pathCost xs v.depths ≤ PM.pathCost xs ys := by
  have h := ok.gapBound many rival
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := 2^b)
  rw [Nat.mul_succ]
  exact Nat.lt_of_le_of_lt h (Nat.add_lt_add_left tiny _)

theorem first_near (src : Source b xs) (rival : PM.Kraft xs.length b ys) :
    PM.pathCost xs (first b xs).depths < PM.pathCost xs ys + peak xs :=
  (bound src).near src.size rival

end RCompress.PrefixCode.Bid
