import Experiments.NWPhaseStudy
import Experiments.NWBillStudy
import Experiments.NWStateStudy
import Experiments.NWStepStudy
import Experiments.NWTraceStudy
import Experiments.NWCopyStudy
import Experiments.NWMemoryStudy
import Experiments.NWOnceStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NWPhase"] => Experiments.NWPhaseStudy.run
  | ["NWBill"] => Experiments.NWBillStudy.run
  | ["NWState"] => Experiments.NWStateStudy.run
  | ["NWStep"] => Experiments.NWStepStudy.run
  | ["NWTrace"] => Experiments.NWTraceStudy.run
  | ["NWCopy"] => Experiments.NWCopyStudy.run
  | ["NWMemory"] => Experiments.NWMemoryStudy.run
  | ["NWOnce"] => Experiments.NWOnceStudy.run
  | _ => throw <| IO.userError "Choose NWPhase, NWBill, NWState, NWStep, NWTrace, NWCopy, NWMemory, NWOnce."
