import Experiments.MQCardStudy
import Experiments.MQFeeStudy
import Experiments.MQOrderStudy
import Experiments.MQValidStudy
import Experiments.MQGuardStudy
import Experiments.MQFoldStudy
import Experiments.MQWinStudy
import Experiments.MQAllStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MQCard"] => Experiments.MQCardStudy.run
  | ["MQFee"] => Experiments.MQFeeStudy.run
  | ["MQOrder"] => Experiments.MQOrderStudy.run
  | ["MQValid"] => Experiments.MQValidStudy.run
  | ["MQGuard"] => Experiments.MQGuardStudy.run
  | ["MQFold"] => Experiments.MQFoldStudy.run
  | ["MQWin"] => Experiments.MQWinStudy.run
  | ["MQAll"] => Experiments.MQAllStudy.run
  | _ => throw <| IO.userError "Choose MQCard, MQFee, MQOrder, MQValid, MQGuard, MQFold, MQWin, MQAll."
