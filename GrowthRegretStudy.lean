import Experiments.NSLossStudy
import Experiments.NSSpecStudy
import Experiments.NSOracleStudy
import Experiments.NSBudgetStudy
import Experiments.NSBaseStudy
import Experiments.NSEquationStudy
import Experiments.NSCheckStudy
import Experiments.NSHighStudy
import Experiments.NSBinaryStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NSLoss"] => Experiments.NSLossStudy.run
  | ["NSSpec"] => Experiments.NSSpecStudy.run
  | ["NSOracle"] => Experiments.NSOracleStudy.run
  | ["NSBudget"] => Experiments.NSBudgetStudy.run
  | ["NSBase"] => Experiments.NSBaseStudy.run
  | ["NSEquation"] => Experiments.NSEquationStudy.run
  | ["NSCheck"] => Experiments.NSCheckStudy.run
  | ["NSHigh"] => Experiments.NSHighStudy.run
  | ["NSBinary"] => Experiments.NSBinaryStudy.run
  | _ => throw <| IO.userError "Choose NSLoss, NSSpec, NSOracle, NSBudget, NSBase, NSEquation, NSCheck, NSHigh, NSBinary."
