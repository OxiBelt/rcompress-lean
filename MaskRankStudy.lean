import Experiments.MJGapStudy
import Experiments.MJAtStudy
import Experiments.MJCodeStudy
import Experiments.MJReadStudy
import Experiments.MJTotalStudy
import Experiments.MJPlanStudy
import Experiments.MJWordStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MJGap"] => Experiments.MJGapStudy.run
  | ["MJAt"] => Experiments.MJAtStudy.run
  | ["MJCode"] => Experiments.MJCodeStudy.run
  | ["MJRead"] => Experiments.MJReadStudy.run
  | ["MJTotal"] => Experiments.MJTotalStudy.run
  | ["MJPlan"] => Experiments.MJPlanStudy.run
  | ["MJWord"] => Experiments.MJWordStudy.run
  | _ => throw <| IO.userError "Choose MJGap, MJAt, MJCode, MJRead, MJTotal, MJPlan, MJWord."
