import Experiments.NWLoopStudy
import Experiments.NWViewStudy
import Experiments.NWTapeStudy
import Experiments.NWMatchStudy
import Experiments.NWCommitStudy
import Experiments.NWRoundStudy
import Experiments.NWPriceStudy
import Experiments.NWRunStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NWLoop"] => Experiments.NWLoopStudy.run
  | ["NWView"] => Experiments.NWViewStudy.run
  | ["NWTape"] => Experiments.NWTapeStudy.run
  | ["NWMatch"] => Experiments.NWMatchStudy.run
  | ["NWCommit"] => Experiments.NWCommitStudy.run
  | ["NWRound"] => Experiments.NWRoundStudy.run
  | ["NWPrice"] => Experiments.NWPriceStudy.run
  | ["NWRun"] => Experiments.NWRunStudy.run
  | _ => throw <| IO.userError "Choose NWLoop, NWView, NWTape, NWMatch, NWCommit, NWRound, NWPrice, NWRun."
