import Experiments.NTEqStudy
import Experiments.NTGreedyStudy
import Experiments.NTScaleStudy
import Experiments.NTApplyStudy
import Experiments.NTDirectStudy
import Experiments.NTTwoStudy
import Experiments.NTPowerStudy
import Experiments.NTWindowStudy
import Experiments.NTFailureStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NTEq"] => Experiments.NTEqStudy.run
  | ["NTGreedy"] => Experiments.NTGreedyStudy.run
  | ["NTScale"] => Experiments.NTScaleStudy.run
  | ["NTApply"] => Experiments.NTApplyStudy.run
  | ["NTDirect"] => Experiments.NTDirectStudy.run
  | ["NTTwo"] => Experiments.NTTwoStudy.run
  | ["NTPower"] => Experiments.NTPowerStudy.run
  | ["NTWindow"] => Experiments.NTWindowStudy.run
  | ["NTFailure"] => Experiments.NTFailureStudy.run
  | _ => throw <| IO.userError "Choose NTEq, NTGreedy, NTScale, NTApply, NTDirect, NTTwo, NTPower, NTWindow, NTFailure."
