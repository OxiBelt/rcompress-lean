import Experiments.NRLaneStudy
import Experiments.NRMaskStudy
import Experiments.NRBlockStudy
import Experiments.NRChargeStudy
import Experiments.NRStepStudy
import Experiments.NRRunStudy
import Experiments.NRPrevStudy
import Experiments.NRTraceStudy
import Experiments.NRTotalStudy
import Experiments.NRStatsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NRLane"] => Experiments.NRLaneStudy.run
  | ["NRMask"] => Experiments.NRMaskStudy.run
  | ["NRBlock"] => Experiments.NRBlockStudy.run
  | ["NRCharge"] => Experiments.NRChargeStudy.run
  | ["NRStep"] => Experiments.NRStepStudy.run
  | ["NRRun"] => Experiments.NRRunStudy.run
  | ["NRPrev"] => Experiments.NRPrevStudy.run
  | ["NRTrace"] => Experiments.NRTraceStudy.run
  | ["NRTotal"] => Experiments.NRTotalStudy.run
  | ["NRStats"] => Experiments.NRStatsStudy.run
  | _ => throw <| IO.userError "Choose NRLane, NRMask, NRBlock, NRCharge, NRStep, NRRun, NRPrev, NRTrace, NRTotal, NRStats."
