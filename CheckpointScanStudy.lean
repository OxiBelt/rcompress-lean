import Experiments.NFShiftStudy
import Experiments.NFInsideStudy
import Experiments.NFNoScanStudy
import Experiments.NFReachStudy
import Experiments.NFFastStudy
import Experiments.NFReadStudy
import Experiments.NFStopStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NFShift"] => Experiments.NFShiftStudy.run
  | ["NFInside"] => Experiments.NFInsideStudy.run
  | ["NFNoScan"] => Experiments.NFNoScanStudy.run
  | ["NFReach"] => Experiments.NFReachStudy.run
  | ["NFFast"] => Experiments.NFFastStudy.run
  | ["NFRead"] => Experiments.NFReadStudy.run
  | ["NFStop"] => Experiments.NFStopStudy.run
  | _ => throw <| IO.userError "Choose NFShift, NFInside, NFNoScan, NFReach, NFFast, NFRead, NFStop."
