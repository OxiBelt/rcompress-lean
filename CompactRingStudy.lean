import Experiments.OCCountStudy
import Experiments.OCSeekStudy
import Experiments.OCLocStudy
import Experiments.OCWipeStudy
import Experiments.OCSplitStudy
import Experiments.OCArrayStudy
import Experiments.OCBoundStudy
import Experiments.OCBatchStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OCCount"] => Experiments.OCCountStudy.run
  | ["OCSeek"] => Experiments.OCSeekStudy.run
  | ["OCLoc"] => Experiments.OCLocStudy.run
  | ["OCWipe"] => Experiments.OCWipeStudy.run
  | ["OCSplit"] => Experiments.OCSplitStudy.run
  | ["OCArray"] => Experiments.OCArrayStudy.run
  | ["OCBound"] => Experiments.OCBoundStudy.run
  | ["OCBatch"] => Experiments.OCBatchStudy.run
  | _ => throw <| IO.userError "Choose OCCount, OCSeek, OCLoc, OCWipe, OCSplit, OCArray, OCBound, OCBatch."
