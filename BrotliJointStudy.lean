import Experiments.MCPairStudy
import Experiments.MCStripeStudy
import Experiments.MCLaneStudy
import Experiments.MCInsertStudy
import Experiments.MCVecStudy
import Experiments.MCActStudy
import Experiments.MCFlowStudy
import Experiments.MCBuildStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MCPair"] => Experiments.MCPairStudy.run
  | ["MCStripe"] => Experiments.MCStripeStudy.run
  | ["MCLane"] => Experiments.MCLaneStudy.run
  | ["MCInsert"] => Experiments.MCInsertStudy.run
  | ["MCVec"] => Experiments.MCVecStudy.run
  | ["MCAct"] => Experiments.MCActStudy.run
  | ["MCFlow"] => Experiments.MCFlowStudy.run
  | ["MCBuild"] => Experiments.MCBuildStudy.run
  | _ => throw <| IO.userError "Choose MCPair, MCStripe, MCLane, MCInsert, MCVec, MCAct, MCFlow, MCBuild."
