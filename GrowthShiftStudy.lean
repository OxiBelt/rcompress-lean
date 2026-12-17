import Experiments.NVPowerStudy
import Experiments.NVPivotStudy
import Experiments.NVMoveStudy
import Experiments.NVChangeStudy
import Experiments.NVFilterStudy
import Experiments.NVCountStudy
import Experiments.NVFormulaStudy
import Experiments.NVPeakStudy
import Experiments.NVFinalStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NVPower"] => Experiments.NVPowerStudy.run
  | ["NVPivot"] => Experiments.NVPivotStudy.run
  | ["NVMove"] => Experiments.NVMoveStudy.run
  | ["NVChange"] => Experiments.NVChangeStudy.run
  | ["NVFilter"] => Experiments.NVFilterStudy.run
  | ["NVCount"] => Experiments.NVCountStudy.run
  | ["NVFormula"] => Experiments.NVFormulaStudy.run
  | ["NVPeak"] => Experiments.NVPeakStudy.run
  | ["NVFinal"] => Experiments.NVFinalStudy.run
  | _ => throw <| IO.userError "Choose NVPower, NVPivot, NVMove, NVChange, NVFilter, NVCount, NVFormula, NVPeak, NVFinal."
