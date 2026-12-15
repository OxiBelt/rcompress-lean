import RCompress.Cost.CombRepair
import RCompress.Prefix.OmitTop

namespace RCompress.PrefixCode.Bid.Repair

def counterexample := [1,6,12,12]

theorem alternative : PM.Complete 4 3 [3,3,2,1] ∧
    PM.pathCost counterexample [3,3,2,1] = 57 := by
  exact ⟨⟨by decide,by decide,by decide⟩,by decide⟩

theorem estimate : Bid.price 3 counterexample = 48 := by
  have src : Source 3 counterexample :=
    ⟨by decide,by unfold Positive;decide,by decide,by decide⟩
  have yes := (threshold src 48).mp (by decide +kernel)
  have no := mt (threshold src 47).mpr (by decide +kernel)
  omega

theorem optimum {ls : List Nat} (other : PM.Kraft 4 3 ls) :
    57 ≤ PM.pathCost counterexample ls := by
  have live : Witness 3 48 counterexample [3,3,2,1] := by
    repeat first | apply Witness.step | exact Witness.nil | decide
  have eq := live.lower (ks := ls) other.size (fun _ h =>
    ⟨other.positive (by decide) h,other.depth _ h⟩)
  have cap := Nat.mul_le_mul_left 48 other.space
  rw [alternative.2,show PM.area 3 [3,3,2,1] = 2^3 by decide] at eq
  omega

theorem remains :
    build 3 counterexample = [2,2,2,2] ∧
    PM.pathCost counterexample (both 3 counterexample) = 62 := by
  unfold both trial excess previous build first
  rw [estimate]
  decide +kernel

end RCompress.PrefixCode.Bid.Repair
