import Experiments.NLBidStudy
import Experiments.NLSemStudy
import Experiments.NLAllStudy
import Experiments.NLScaleStudy
import Experiments.NLReachStudy
import Experiments.NLClipStudy
import Experiments.NLDominanceStudy
import Experiments.NLTripleStudy
import Experiments.NLOracleStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NLBid"] => Experiments.NLBidStudy.run
  | ["NLSem"] => Experiments.NLSemStudy.run
  | ["NLAll"] => Experiments.NLAllStudy.run
  | ["NLScale"] => Experiments.NLScaleStudy.run
  | ["NLReach"] => Experiments.NLReachStudy.run
  | ["NLClip"] => Experiments.NLClipStudy.run
  | ["NLDominance"] => Experiments.NLDominanceStudy.run
  | ["NLTriple"] => Experiments.NLTripleStudy.run
  | ["NLOracle"] => Experiments.NLOracleStudy.run
  | _ => throw <| IO.userError "Choose NLBid, NLSem, NLAll, NLScale, NLReach, NLClip, NLDominance, NLTriple, NLOracle."
