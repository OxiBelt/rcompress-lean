import Experiments.OBEventStudy
import Experiments.OBUniformStudy
import Experiments.OBBillStudy
import Experiments.OBTickStudy
import Experiments.OBTraceStudy
import Experiments.OBSameStudy
import Experiments.OBFoldStudy
import Experiments.OBPlanStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OBEvent"] => Experiments.OBEventStudy.run
  | ["OBUniform"] => Experiments.OBUniformStudy.run
  | ["OBBill"] => Experiments.OBBillStudy.run
  | ["OBTick"] => Experiments.OBTickStudy.run
  | ["OBTrace"] => Experiments.OBTraceStudy.run
  | ["OBSame"] => Experiments.OBSameStudy.run
  | ["OBFold"] => Experiments.OBFoldStudy.run
  | ["OBPlan"] => Experiments.OBPlanStudy.run
  | _ => throw <| IO.userError "Choose OBEvent, OBUniform, OBBill, OBTick, OBTrace, OBSame, OBFold, OBPlan."
