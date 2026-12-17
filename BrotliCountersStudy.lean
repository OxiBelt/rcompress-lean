import Experiments.MBMoveStudy
import Experiments.MBPackStudy
import Experiments.MBComposeStudy
import Experiments.MBFirstStudy
import Experiments.MBSeenStudy
import Experiments.MBReachStudy
import Experiments.MBSmallStudy
import Experiments.MBWideStudy
import Experiments.MBRotateStudy
import Experiments.MBCapStudy
import Experiments.MBRealStudy
import Experiments.MBWitnessStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MBMove"] => Experiments.MBMoveStudy.run
  | ["MBPack"] => Experiments.MBPackStudy.run
  | ["MBCompose"] => Experiments.MBComposeStudy.run
  | ["MBFirst"] => Experiments.MBFirstStudy.run
  | ["MBSeen"] => Experiments.MBSeenStudy.run
  | ["MBReach"] => Experiments.MBReachStudy.run
  | ["MBSmall"] => Experiments.MBSmallStudy.run
  | ["MBWide"] => Experiments.MBWideStudy.run
  | ["MBRotate"] => Experiments.MBRotateStudy.run
  | ["MBCap"] => Experiments.MBCapStudy.run
  | ["MBReal"] => Experiments.MBRealStudy.run
  | ["MBWitness"] => Experiments.MBWitnessStudy.run
  | _ => throw <| IO.userError "Choose MBMove, MBPack, MBCompose, MBFirst, MBSeen, MBReach, MBSmall, MBWide, MBRotate, MBCap, MBReal, MBWitness."
