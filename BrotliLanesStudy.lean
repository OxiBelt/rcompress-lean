import Experiments.MDFlagsStudy
import Experiments.MDOwnerStudy
import Experiments.MDBodyStudy
import Experiments.MDMeaningStudy
import Experiments.MDGatherStudy
import Experiments.MDVectorStudy
import Experiments.MDPassStudy
import Experiments.MDTreeStudy
import Experiments.MDStatsStudy
import Experiments.MDExactStudy
import Experiments.MDApplyStudy
import Experiments.MDReplayStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MDFlags"] => Experiments.MDFlagsStudy.run
  | ["MDOwner"] => Experiments.MDOwnerStudy.run
  | ["MDBody"] => Experiments.MDBodyStudy.run
  | ["MDMeaning"] => Experiments.MDMeaningStudy.run
  | ["MDGather"] => Experiments.MDGatherStudy.run
  | ["MDVector"] => Experiments.MDVectorStudy.run
  | ["MDPass"] => Experiments.MDPassStudy.run
  | ["MDTree"] => Experiments.MDTreeStudy.run
  | ["MDStats"] => Experiments.MDStatsStudy.run
  | ["MDExact"] => Experiments.MDExactStudy.run
  | ["MDApply"] => Experiments.MDApplyStudy.run
  | ["MDReplay"] => Experiments.MDReplayStudy.run
  | _ => throw <| IO.userError "Choose MDFlags, MDOwner, MDBody, MDMeaning, MDGather, MDVector, MDPass, MDTree, MDStats, MDExact, MDApply, MDReplay."
