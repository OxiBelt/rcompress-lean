import Experiments.NBMeetStudy
import Experiments.NBTreeStudy
import Experiments.NBScanStudy
import Experiments.NBDiameterStudy
import Experiments.NBStorageStudy
import Experiments.NBChunkStudy
import Experiments.NBPolicyStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NBMeet"] => Experiments.NBMeetStudy.run
  | ["NBTree"] => Experiments.NBTreeStudy.run
  | ["NBScan"] => Experiments.NBScanStudy.run
  | ["NBDiameter"] => Experiments.NBDiameterStudy.run
  | ["NBStorage"] => Experiments.NBStorageStudy.run
  | ["NBChunk"] => Experiments.NBChunkStudy.run
  | ["NBPolicy"] => Experiments.NBPolicyStudy.run
  | _ => throw <| IO.userError "Choose NBMeet, NBTree, NBScan, NBDiameter, NBStorage, NBChunk, NBPolicy."
