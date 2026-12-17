import Experiments.MLArrayStudy
import Experiments.MLSizeStudy
import Experiments.MLStartStudy
import Experiments.MLReadStudy
import Experiments.MLTotalCostStudy
import Experiments.MLCombStudy
import Experiments.MLTogetherStudy
import Experiments.MLStepsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MLArray"] => Experiments.MLArrayStudy.run
  | ["MLSize"] => Experiments.MLSizeStudy.run
  | ["MLStart"] => Experiments.MLStartStudy.run
  | ["MLRead"] => Experiments.MLReadStudy.run
  | ["MLTotalCost"] => Experiments.MLTotalCostStudy.run
  | ["MLComb"] => Experiments.MLCombStudy.run
  | ["MLTogether"] => Experiments.MLTogetherStudy.run
  | ["MLSteps"] => Experiments.MLStepsStudy.run
  | _ => throw <| IO.userError "Choose MLArray, MLSize, MLStart, MLRead, MLTotalCost, MLComb, MLTogether, MLSteps."
