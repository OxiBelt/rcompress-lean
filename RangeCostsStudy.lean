import Experiments.MSSetupStudy
import Experiments.MSCrossStudy
import Experiments.MSHoistStudy
import Experiments.MSPolicyStudy
import Experiments.MSProfileStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MSSetup"] => Experiments.MSSetupStudy.run
  | ["MSCross"] => Experiments.MSCrossStudy.run
  | ["MSHoist"] => Experiments.MSHoistStudy.run
  | ["MSPolicy"] => Experiments.MSPolicyStudy.run
  | ["MSProfile"] => Experiments.MSProfileStudy.run
  | _ => throw <| IO.userError "Choose MSSetup, MSCross, MSHoist, MSPolicy, MSProfile."
