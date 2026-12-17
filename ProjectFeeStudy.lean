import Experiments.NDCostStudy
import Experiments.NDCallsStudy
import Experiments.NDTradeStudy
import Experiments.NDCheckStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NDCost"] => Experiments.NDCostStudy.run
  | ["NDCalls"] => Experiments.NDCallsStudy.run
  | ["NDTrade"] => Experiments.NDTradeStudy.run
  | ["NDCheck"] => Experiments.NDCheckStudy.run
  | _ => throw <| IO.userError "Choose NDCost, NDCalls, NDTrade, NDCheck."
