import Experiments.MRJoinStudy
import Experiments.MRRangeStudy
import Experiments.MRCoverStudy
import Experiments.MRInitStudy
import Experiments.MRStepStudy
import Experiments.MRScanStudy
import Experiments.MRTwinStudy
import Experiments.MRSmallStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MRJoin"] => Experiments.MRJoinStudy.run
  | ["MRRange"] => Experiments.MRRangeStudy.run
  | ["MRCover"] => Experiments.MRCoverStudy.run
  | ["MRInit"] => Experiments.MRInitStudy.run
  | ["MRStep"] => Experiments.MRStepStudy.run
  | ["MRScan"] => Experiments.MRScanStudy.run
  | ["MRTwin"] => Experiments.MRTwinStudy.run
  | ["MRSmall"] => Experiments.MRSmallStudy.run
  | _ => throw <| IO.userError "Choose MRJoin, MRRange, MRCover, MRInit, MRStep, MRScan, MRTwin, MRSmall."
