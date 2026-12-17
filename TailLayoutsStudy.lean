import Experiments.MPFixedStudy
import Experiments.MPUseStudy
import Experiments.MPManyStudy
import Experiments.MPRescueStudy
import Experiments.MPStreamStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MPFixed"] => Experiments.MPFixedStudy.run
  | ["MPUse"] => Experiments.MPUseStudy.run
  | ["MPMany"] => Experiments.MPManyStudy.run
  | ["MPRescue"] => Experiments.MPRescueStudy.run
  | ["MPStream"] => Experiments.MPStreamStudy.run
  | _ => throw <| IO.userError "Choose MPFixed, MPUse, MPMany, MPRescue, MPStream."
