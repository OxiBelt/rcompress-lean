import Experiments.NJMoveStudy
import Experiments.NJGainStudy
import Experiments.NJOptStudy
import Experiments.NJOrderStudy
import Experiments.NJRouteStudy
import Experiments.NJCountStudy
import Experiments.NJCostStudy
import Experiments.NJPlanStudy
import Experiments.NJTreeStudy
import Experiments.NJCompileStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NJMove"] => Experiments.NJMoveStudy.run
  | ["NJGain"] => Experiments.NJGainStudy.run
  | ["NJOpt"] => Experiments.NJOptStudy.run
  | ["NJOrder"] => Experiments.NJOrderStudy.run
  | ["NJRoute"] => Experiments.NJRouteStudy.run
  | ["NJCount"] => Experiments.NJCountStudy.run
  | ["NJCost"] => Experiments.NJCostStudy.run
  | ["NJPlan"] => Experiments.NJPlanStudy.run
  | ["NJTree"] => Experiments.NJTreeStudy.run
  | ["NJCompile"] => Experiments.NJCompileStudy.run
  | _ => throw <| IO.userError "Choose NJMove, NJGain, NJOpt, NJOrder, NJRoute, NJCount, NJCost, NJPlan, NJTree, NJCompile."
