import Experiments.NUJumpStudy
import Experiments.NUStepStudy
import Experiments.NUPowerStudy
import Experiments.NURecordStudy
import Experiments.NURoundStudy
import Experiments.NUParentStudy
import Experiments.NUCostStudy
import Experiments.NUActualStudy
import Experiments.NUCapStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NUJump"] => Experiments.NUJumpStudy.run
  | ["NUStep"] => Experiments.NUStepStudy.run
  | ["NUPower"] => Experiments.NUPowerStudy.run
  | ["NURecord"] => Experiments.NURecordStudy.run
  | ["NURound"] => Experiments.NURoundStudy.run
  | ["NUParent"] => Experiments.NUParentStudy.run
  | ["NUCost"] => Experiments.NUCostStudy.run
  | ["NUActual"] => Experiments.NUActualStudy.run
  | ["NUCap"] => Experiments.NUCapStudy.run
  | _ => throw <| IO.userError "Choose NUJump, NUStep, NUPower, NURecord, NURound, NUParent, NUCost, NUActual, NUCap."
