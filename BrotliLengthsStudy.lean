import Experiments.LXExtentStudy
import Experiments.LXZeroStudy
import Experiments.LXGateStudy
import Experiments.LXMergeStudy
import Experiments.LXCountStudy
import Experiments.LXCeilingStudy
import Experiments.LXLowerStudy
import Experiments.LXChoiceStudy
import Experiments.LXStackStudy
import Experiments.LXQualifyStudy
import Experiments.LXWinnerStudy
import Experiments.LXPacketStudy
import Experiments.LXBruteStudy
import Experiments.LXFilesStudy
import Experiments.LXResultsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["LXExtent"] => Experiments.LXExtentStudy.run
  | ["LXZero"] => Experiments.LXZeroStudy.run
  | ["LXGate"] => Experiments.LXGateStudy.run
  | ["LXMerge"] => Experiments.LXMergeStudy.run
  | ["LXCount"] => Experiments.LXCountStudy.run
  | ["LXCeiling"] => Experiments.LXCeilingStudy.run
  | ["LXLower"] => Experiments.LXLowerStudy.run
  | ["LXChoice"] => Experiments.LXChoiceStudy.run
  | ["LXStack"] => Experiments.LXStackStudy.run
  | ["LXQualify"] => Experiments.LXQualifyStudy.run
  | ["LXWinner"] => Experiments.LXWinnerStudy.run
  | ["LXPacket"] => Experiments.LXPacketStudy.run
  | ["LXBrute"] => Experiments.LXBruteStudy.run
  | ["LXFiles"] => Experiments.LXFilesStudy.run
  | ["LXResults"] => Experiments.LXResultsStudy.run
  | _ => throw <| IO.userError "Choose LXExtent, LXZero, LXGate, LXMerge, LXCount, LXCeiling, LXLower, LXChoice, LXStack, LXQualify, LXWinner, LXPacket, LXBrute, LXFiles, LXResults."
