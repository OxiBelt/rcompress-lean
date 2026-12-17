import Experiments.MCCountStudy
import Experiments.MCCarryStudy
import Experiments.MCFieldsStudy
import Experiments.MCSweepStudy
import Experiments.MCTallyStudy
import Experiments.MCMaskStudy
import Experiments.MCCycleStudy
import Experiments.MCEndStudy
import Experiments.MCBitsStudy
import Experiments.MCLimitsStudy
import Experiments.MCRectStudy
import Experiments.MCOrientStudy
import Experiments.MCClassStudy
import Experiments.MCRankStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MCCount"] => Experiments.MCCountStudy.run
  | ["MCCarry"] => Experiments.MCCarryStudy.run
  | ["MCFields"] => Experiments.MCFieldsStudy.run
  | ["MCSweep"] => Experiments.MCSweepStudy.run
  | ["MCTally"] => Experiments.MCTallyStudy.run
  | ["MCMask"] => Experiments.MCMaskStudy.run
  | ["MCCycle"] => Experiments.MCCycleStudy.run
  | ["MCEnd"] => Experiments.MCEndStudy.run
  | ["MCBits"] => Experiments.MCBitsStudy.run
  | ["MCLimits"] => Experiments.MCLimitsStudy.run
  | ["MCRect"] => Experiments.MCRectStudy.run
  | ["MCOrient"] => Experiments.MCOrientStudy.run
  | ["MCClass"] => Experiments.MCClassStudy.run
  | ["MCRank"] => Experiments.MCRankStudy.run
  | _ => throw <| IO.userError "Choose MCCount, MCCarry, MCFields, MCSweep, MCTally, MCMask, MCCycle, MCEnd, MCBits, MCLimits, MCRect, MCOrient, MCClass, MCRank."
