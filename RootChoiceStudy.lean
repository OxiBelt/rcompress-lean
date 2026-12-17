import Experiments.MTDigitStudy
import Experiments.MTInverseStudy
import Experiments.MTMiddleStudy
import Experiments.MTGoalStudy
import Experiments.MTCellsStudy
import Experiments.MTPairStudy
import Experiments.MTHiddenStudy
import Experiments.MTPlanStudy
import Experiments.MTAnswerStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MTDigit"] => Experiments.MTDigitStudy.run
  | ["MTInverse"] => Experiments.MTInverseStudy.run
  | ["MTMiddle"] => Experiments.MTMiddleStudy.run
  | ["MTGoal"] => Experiments.MTGoalStudy.run
  | ["MTCells"] => Experiments.MTCellsStudy.run
  | ["MTPair"] => Experiments.MTPairStudy.run
  | ["MTHidden"] => Experiments.MTHiddenStudy.run
  | ["MTPlan"] => Experiments.MTPlanStudy.run
  | ["MTAnswer"] => Experiments.MTAnswerStudy.run
  | _ => throw <| IO.userError "Choose MTDigit, MTInverse, MTMiddle, MTGoal, MTCells, MTPair, MTHidden, MTPlan, MTAnswer."
