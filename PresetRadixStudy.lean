import Experiments.NBPackStudy
import Experiments.NBBlockStudy
import Experiments.NBJointStudy
import Experiments.NBArrayStudy
import Experiments.NBRatesStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NBPack"] => Experiments.NBPackStudy.run
  | ["NBBlock"] => Experiments.NBBlockStudy.run
  | ["NBJoint"] => Experiments.NBJointStudy.run
  | ["NBArray"] => Experiments.NBArrayStudy.run
  | ["NBRates"] => Experiments.NBRatesStudy.run
  | _ => throw <| IO.userError "Choose NBPack, NBBlock, NBJoint, NBArray, NBRates."
