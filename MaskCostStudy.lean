import Experiments.MJSlowStudy
import Experiments.MJUpperStudy
import Experiments.MJCostStudy
import Experiments.MJRejectStudy
import Experiments.MJCycleStudy
import Experiments.MJStoreStudy
import Experiments.MJFullStudy
import Experiments.MJTrialsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MJSlow"] => Experiments.MJSlowStudy.run
  | ["MJUpper"] => Experiments.MJUpperStudy.run
  | ["MJCost"] => Experiments.MJCostStudy.run
  | ["MJReject"] => Experiments.MJRejectStudy.run
  | ["MJCycle"] => Experiments.MJCycleStudy.run
  | ["MJStore"] => Experiments.MJStoreStudy.run
  | ["MJFull"] => Experiments.MJFullStudy.run
  | ["MJTrials"] => Experiments.MJTrialsStudy.run
  | _ => throw <| IO.userError "Choose MJSlow, MJUpper, MJCost, MJReject, MJCycle, MJStore, MJFull, MJTrials."
