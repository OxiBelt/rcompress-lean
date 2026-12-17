import Experiments.NNRecoverStudy
import Experiments.NNSolveStudy
import Experiments.NNTrialStudy
import Experiments.NNWindowStudy
import Experiments.NNResetStudy
import Experiments.NNBeltStudy
import Experiments.NNChangeStudy
import Experiments.NNConflictStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NNRecover"] => Experiments.NNRecoverStudy.run
  | ["NNSolve"] => Experiments.NNSolveStudy.run
  | ["NNTrial"] => Experiments.NNTrialStudy.run
  | ["NNWindow"] => Experiments.NNWindowStudy.run
  | ["NNReset"] => Experiments.NNResetStudy.run
  | ["NNBelt"] => Experiments.NNBeltStudy.run
  | ["NNChange"] => Experiments.NNChangeStudy.run
  | ["NNConflict"] => Experiments.NNConflictStudy.run
  | _ => throw <| IO.userError "Choose NNRecover, NNSolve, NNTrial, NNWindow, NNReset, NNBelt, NNChange, NNConflict."
