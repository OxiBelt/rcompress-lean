import RCompress.Prefix.NoRoom

namespace RCompress.PrefixCode.Bid

def build (b : Nat) (xs : List Nat) :=
  let base := first b xs
  (fill b base.depths base.gap).depths

variable {xs ys : List Nat} {b : Nat}

theorem finishing (src : Source b xs) :
    let pre := first b xs
    let ready := fill b pre.depths pre.gap
    Pass b xs pre.depths pre.gap ready ∧ ready.gap = 0 := by
  have ok := bound src
  obtain ⟨len,all⟩ := ok.chosen.shape
  have step := result src.weights len all (first b xs).gap
  exact ⟨step,step.full src.depth src.size ok.mass⟩

theorem complete (src : Source b xs) :
    PM.Complete xs.length b (build b xs) := by
  have ok := (finishing src).1
  refine ⟨ok.size,ok.legal,?_⟩
  have h := ok.consumed.trans (bound src).mass
  rw [(finishing src).2,Nat.add_zero] at h
  exact (PM.occupancy ok.legal).trans h

theorem bounded (src : Source b xs) (rival : PM.Kraft xs.length b ys) :
    PM.pathCost xs (build b xs) < PM.pathCost xs ys + peak xs :=
  Nat.lt_of_le_of_lt (finishing src).1.cheaper (first_near src rival)

theorem strictly (src : Source b xs) (gap : 0 < (first b xs).gap) :
    PM.pathCost xs (build b xs) < PM.pathCost xs (first b xs).depths := by
  obtain ⟨done,used⟩ := finishing src
  refine Nat.lt_of_le_of_ne done.cheaper (fun eq => ?_)
  exact Nat.ne_of_gt gap ((done.equal eq).symm.trans used)

end RCompress.PrefixCode.Bid
