import Experiments.MOFiniteStudy
import Experiments.MOGridStudy
import Experiments.MOSumStudy
import Experiments.MOPascalStudy
import Experiments.MOQueryStudy
import Experiments.MOPlansStudy
import Experiments.MOChooseStudy
import Experiments.MOTryStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MOFinite"] => Experiments.MOFiniteStudy.run
  | ["MOGrid"] => Experiments.MOGridStudy.run
  | ["MOSum"] => Experiments.MOSumStudy.run
  | ["MOPascal"] => Experiments.MOPascalStudy.run
  | ["MOQuery"] => Experiments.MOQueryStudy.run
  | ["MOPlans"] => Experiments.MOPlansStudy.run
  | ["MOChoose"] => Experiments.MOChooseStudy.run
  | ["MOTry"] => Experiments.MOTryStudy.run
  | _ => throw <| IO.userError "Choose MOFinite, MOGrid, MOSum, MOPascal, MOQuery, MOPlans, MOChoose, MOTry."
