import Experiments.MHValidStudy
import Experiments.MHFaithStudy
import Experiments.MHMergeStudy
import Experiments.MHIndexStudy
import Experiments.MHKeysStudy
import Experiments.MHPlanStudy
import Experiments.MHMatchStudy
import Experiments.MHFrameStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MHValid"] => Experiments.MHValidStudy.run
  | ["MHFaith"] => Experiments.MHFaithStudy.run
  | ["MHMerge"] => Experiments.MHMergeStudy.run
  | ["MHIndex"] => Experiments.MHIndexStudy.run
  | ["MHKeys"] => Experiments.MHKeysStudy.run
  | ["MHPlan"] => Experiments.MHPlanStudy.run
  | ["MHMatch"] => Experiments.MHMatchStudy.run
  | ["MHFrame"] => Experiments.MHFrameStudy.run
  | _ => throw <| IO.userError "Choose MHValid, MHFaith, MHMerge, MHIndex, MHKeys, MHPlan, MHMatch, MHFrame."
