import Experiments.NPWordStudy
import Experiments.NPBitStudy
import Experiments.NPPaidStudy
import Experiments.NPFaithStudy
import Experiments.NPNextStudy
import Experiments.NPRangeStudy
import Experiments.NPScanStudy
import Experiments.NPStateStudy
import Experiments.NPRunStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NPWord"] => Experiments.NPWordStudy.run
  | ["NPBit"] => Experiments.NPBitStudy.run
  | ["NPPaid"] => Experiments.NPPaidStudy.run
  | ["NPFaith"] => Experiments.NPFaithStudy.run
  | ["NPNext"] => Experiments.NPNextStudy.run
  | ["NPRange"] => Experiments.NPRangeStudy.run
  | ["NPScan"] => Experiments.NPScanStudy.run
  | ["NPState"] => Experiments.NPStateStudy.run
  | ["NPRun"] => Experiments.NPRunStudy.run
  | _ => throw <| IO.userError "Choose NPWord, NPBit, NPPaid, NPFaith, NPNext, NPRange, NPScan, NPState, NPRun."
