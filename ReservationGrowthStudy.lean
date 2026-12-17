import Experiments.NLNegativeStudy
import Experiments.NLCompareStudy
import Experiments.NLUnitStudy
import Experiments.NLDoubleStudy
import Experiments.NLFactorStudy
import Experiments.NLPotentialStudy
import Experiments.NLIndexStudy
import Experiments.NLLowerStudy
import Experiments.NLTightStudy
import Experiments.NLParetoStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NLNegative"] => Experiments.NLNegativeStudy.run
  | ["NLCompare"] => Experiments.NLCompareStudy.run
  | ["NLUnit"] => Experiments.NLUnitStudy.run
  | ["NLDouble"] => Experiments.NLDoubleStudy.run
  | ["NLFactor"] => Experiments.NLFactorStudy.run
  | ["NLPotential"] => Experiments.NLPotentialStudy.run
  | ["NLIndex"] => Experiments.NLIndexStudy.run
  | ["NLLower"] => Experiments.NLLowerStudy.run
  | ["NLTight"] => Experiments.NLTightStudy.run
  | ["NLPareto"] => Experiments.NLParetoStudy.run
  | _ => throw <| IO.userError "Choose NLNegative, NLCompare, NLUnit, NLDouble, NLFactor, NLPotential, NLIndex, NLLower, NLTight, NLPareto."
