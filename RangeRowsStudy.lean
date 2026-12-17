import Experiments.MRShortStudy
import Experiments.MRGuardStudy
import Experiments.MRMergeStudy
import Experiments.MRNextStudy
import Experiments.MRFoldStudy
import Experiments.MRWriteStudy
import Experiments.MRRowsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MRShort"] => Experiments.MRShortStudy.run
  | ["MRGuard"] => Experiments.MRGuardStudy.run
  | ["MRMerge"] => Experiments.MRMergeStudy.run
  | ["MRNext"] => Experiments.MRNextStudy.run
  | ["MRFold"] => Experiments.MRFoldStudy.run
  | ["MRWrite"] => Experiments.MRWriteStudy.run
  | ["MRRows"] => Experiments.MRRowsStudy.run
  | _ => throw <| IO.userError "Choose MRShort, MRGuard, MRMerge, MRNext, MRFold, MRWrite, MRRows."
