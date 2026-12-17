import Experiments.MGBlockStudy
import Experiments.MGCarriesStudy
import Experiments.MGMaskedStudy
import Experiments.MGWorkStudy
import Experiments.MGRecordStudy
import Experiments.MGWordStudy
import Experiments.MGDispatchStudy
import Experiments.MGCopyStudy
import Experiments.MGBitsStudy
import Experiments.MGIssueStudy
import Experiments.MGDecodeStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MGBlock"] => Experiments.MGBlockStudy.run
  | ["MGCarries"] => Experiments.MGCarriesStudy.run
  | ["MGMasked"] => Experiments.MGMaskedStudy.run
  | ["MGWork"] => Experiments.MGWorkStudy.run
  | ["MGRecord"] => Experiments.MGRecordStudy.run
  | ["MGWord"] => Experiments.MGWordStudy.run
  | ["MGDispatch"] => Experiments.MGDispatchStudy.run
  | ["MGCopy"] => Experiments.MGCopyStudy.run
  | ["MGBits"] => Experiments.MGBitsStudy.run
  | ["MGIssue"] => Experiments.MGIssueStudy.run
  | ["MGDecode"] => Experiments.MGDecodeStudy.run
  | _ => throw <| IO.userError "Choose MGBlock, MGCarries, MGMasked, MGWork, MGRecord, MGWord, MGDispatch, MGCopy, MGBits, MGIssue, MGDecode."
