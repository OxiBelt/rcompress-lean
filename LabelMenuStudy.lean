import Experiments.MLOrderStudy
import Experiments.MLBadStudy
import Experiments.MLBuildStudy
import Experiments.MLSelectStudy
import Experiments.MLChoiceStudy
import Experiments.MLCacheStudy
import Experiments.MLFloorStudy
import Experiments.MLProofStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MLOrder"] => Experiments.MLOrderStudy.run
  | ["MLBad"] => Experiments.MLBadStudy.run
  | ["MLBuild"] => Experiments.MLBuildStudy.run
  | ["MLSelect"] => Experiments.MLSelectStudy.run
  | ["MLChoice"] => Experiments.MLChoiceStudy.run
  | ["MLCache"] => Experiments.MLCacheStudy.run
  | ["MLFloor"] => Experiments.MLFloorStudy.run
  | ["MLProof"] => Experiments.MLProofStudy.run
  | _ => throw <| IO.userError "Choose MLOrder, MLBad, MLBuild, MLSelect, MLChoice, MLCache, MLFloor, MLProof."
