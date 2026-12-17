import Experiments.NQBudgetStudy
import Experiments.NQBoundStudy
import Experiments.NQGrowStudy
import Experiments.NQRunStudy
import Experiments.NQEarlyStudy
import Experiments.NQViewStudy
import Experiments.NQResourceStudy
import Experiments.NQFallbackStudy
import Experiments.NQMeasureStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NQBudget"] => Experiments.NQBudgetStudy.run
  | ["NQBound"] => Experiments.NQBoundStudy.run
  | ["NQGrow"] => Experiments.NQGrowStudy.run
  | ["NQRun"] => Experiments.NQRunStudy.run
  | ["NQEarly"] => Experiments.NQEarlyStudy.run
  | ["NQView"] => Experiments.NQViewStudy.run
  | ["NQResource"] => Experiments.NQResourceStudy.run
  | ["NQFallback"] => Experiments.NQFallbackStudy.run
  | ["NQMeasure"] => Experiments.NQMeasureStudy.run
  | _ => throw <| IO.userError "Choose NQBudget, NQBound, NQGrow, NQRun, NQEarly, NQView, NQResource, NQFallback, NQMeasure."
