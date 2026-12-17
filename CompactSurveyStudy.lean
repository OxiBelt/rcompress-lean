import Experiments.ODBatchStudy
import Experiments.ODMeasureStudy
import Experiments.ODSourceStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["ODBatch"] => Experiments.ODBatchStudy.run
  | ["ODMeasure"] => Experiments.ODMeasureStudy.run
  | ["ODSource"] => Experiments.ODSourceStudy.run
  | _ => throw <| IO.userError "Choose ODBatch, ODMeasure, ODSource."
