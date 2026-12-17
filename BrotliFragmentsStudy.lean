import Experiments.MECellStudy
import Experiments.MESplitStudy
import Experiments.MEFlattenStudy
import Experiments.MEGatherStudy
import Experiments.MECostStudy
import Experiments.MEMinStudy
import Experiments.MECycleStudy
import Experiments.MEFermentStudy
import Experiments.MEClampStudy
import Experiments.MEProfileStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MECell"] => Experiments.MECellStudy.run
  | ["MESplit"] => Experiments.MESplitStudy.run
  | ["MEFlatten"] => Experiments.MEFlattenStudy.run
  | ["MEGather"] => Experiments.MEGatherStudy.run
  | ["MECost"] => Experiments.MECostStudy.run
  | ["MEMin"] => Experiments.MEMinStudy.run
  | ["MECycle"] => Experiments.MECycleStudy.run
  | ["MEFerment"] => Experiments.MEFermentStudy.run
  | ["MEClamp"] => Experiments.MEClampStudy.run
  | ["MEProfile"] => Experiments.MEProfileStudy.run
  | _ => throw <| IO.userError "Choose MECell, MESplit, MEFlatten, MEGather, MECost, MEMin, MECycle, MEFerment, MEClamp, MEProfile."
