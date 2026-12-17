import Experiments.NTLawStudy
import Experiments.NTUnitStudy
import Experiments.NTDepthStudy
import Experiments.NTRiseStudy
import Experiments.NTLowerStudy
import Experiments.NTJoinStudy
import Experiments.NTSlopeStudy
import Experiments.NTStretchStudy
import Experiments.NTMaxStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NTLaw"] => Experiments.NTLawStudy.run
  | ["NTUnit"] => Experiments.NTUnitStudy.run
  | ["NTDepth"] => Experiments.NTDepthStudy.run
  | ["NTRise"] => Experiments.NTRiseStudy.run
  | ["NTLower"] => Experiments.NTLowerStudy.run
  | ["NTJoin"] => Experiments.NTJoinStudy.run
  | ["NTSlope"] => Experiments.NTSlopeStudy.run
  | ["NTStretch"] => Experiments.NTStretchStudy.run
  | ["NTMax"] => Experiments.NTMaxStudy.run
  | _ => throw <| IO.userError "Choose NTLaw, NTUnit, NTDepth, NTRise, NTLower, NTJoin, NTSlope, NTStretch, NTMax."
