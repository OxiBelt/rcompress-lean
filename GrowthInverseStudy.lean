import Experiments.NOParentStudy
import Experiments.NOSlopeStudy
import Experiments.NOPathStudy
import Experiments.NOFirstStudy
import Experiments.NOCountStudy
import Experiments.NOLogStudy
import Experiments.NOChargeStudy
import Experiments.NOSafeStudy
import Experiments.NOWinStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NOParent"] => Experiments.NOParentStudy.run
  | ["NOSlope"] => Experiments.NOSlopeStudy.run
  | ["NOPath"] => Experiments.NOPathStudy.run
  | ["NOFirst"] => Experiments.NOFirstStudy.run
  | ["NOCount"] => Experiments.NOCountStudy.run
  | ["NOLog"] => Experiments.NOLogStudy.run
  | ["NOCharge"] => Experiments.NOChargeStudy.run
  | ["NOSafe"] => Experiments.NOSafeStudy.run
  | ["NOWin"] => Experiments.NOWinStudy.run
  | _ => throw <| IO.userError "Choose NOParent, NOSlope, NOPath, NOFirst, NOCount, NOLog, NOCharge, NOSafe, NOWin."
