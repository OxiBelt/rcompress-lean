import Experiments.NKJoinStudy
import Experiments.NKBlockStudy
import Experiments.NKPruneStudy
import Experiments.NKPeakStudy
import Experiments.NKReadStudy
import Experiments.NKCostStudy
import Experiments.NKVectorsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NKJoin"] => Experiments.NKJoinStudy.run
  | ["NKBlock"] => Experiments.NKBlockStudy.run
  | ["NKPrune"] => Experiments.NKPruneStudy.run
  | ["NKPeak"] => Experiments.NKPeakStudy.run
  | ["NKRead"] => Experiments.NKReadStudy.run
  | ["NKCost"] => Experiments.NKCostStudy.run
  | ["NKVectors"] => Experiments.NKVectorsStudy.run
  | _ => throw <| IO.userError "Choose NKJoin, NKBlock, NKPrune, NKPeak, NKRead, NKCost, NKVectors."
