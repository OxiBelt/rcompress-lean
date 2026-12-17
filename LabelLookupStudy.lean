import Experiments.MLScalarStudy
import Experiments.MLTradeStudy
import Experiments.MLFrontStudy
import Experiments.MLSuiteStudy
import Experiments.MLDataStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MLScalar"] => Experiments.MLScalarStudy.run
  | ["MLTrade"] => Experiments.MLTradeStudy.run
  | ["MLFront"] => Experiments.MLFrontStudy.run
  | ["MLSuite"] => Experiments.MLSuiteStudy.run
  | ["MLData"] => Experiments.MLDataStudy.run
  | _ => throw <| IO.userError "Choose MLScalar, MLTrade, MLFront, MLSuite, MLData."
