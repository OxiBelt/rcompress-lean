import Experiments.MNPrefixStudy
import Experiments.MNLevelStudy
import Experiments.MNSumStudy
import Experiments.MNHitStudy
import Experiments.MNUtilityStudy
import Experiments.MNPageStudy
import Experiments.MNMasksStudy
import Experiments.MNRewardStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MNPrefix"] => Experiments.MNPrefixStudy.run
  | ["MNLevel"] => Experiments.MNLevelStudy.run
  | ["MNSum"] => Experiments.MNSumStudy.run
  | ["MNHit"] => Experiments.MNHitStudy.run
  | ["MNUtility"] => Experiments.MNUtilityStudy.run
  | ["MNPage"] => Experiments.MNPageStudy.run
  | ["MNMasks"] => Experiments.MNMasksStudy.run
  | ["MNReward"] => Experiments.MNRewardStudy.run
  | _ => throw <| IO.userError "Choose MNPrefix, MNLevel, MNSum, MNHit, MNUtility, MNPage, MNMasks, MNReward."
