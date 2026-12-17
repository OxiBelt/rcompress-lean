import Experiments.OBRaiseStudy
import Experiments.OBLimitsStudy
import Experiments.OBAdvanceStudy
import Experiments.OBMoveStudy
import Experiments.OBFastStudy
import Experiments.OBSessionStudy
import Experiments.OBViewStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OBRaise"] => Experiments.OBRaiseStudy.run
  | ["OBLimits"] => Experiments.OBLimitsStudy.run
  | ["OBAdvance"] => Experiments.OBAdvanceStudy.run
  | ["OBMove"] => Experiments.OBMoveStudy.run
  | ["OBFast"] => Experiments.OBFastStudy.run
  | ["OBSession"] => Experiments.OBSessionStudy.run
  | ["OBView"] => Experiments.OBViewStudy.run
  | _ => throw <| IO.userError "Choose OBRaise, OBLimits, OBAdvance, OBMove, OBFast, OBSession, OBView."
