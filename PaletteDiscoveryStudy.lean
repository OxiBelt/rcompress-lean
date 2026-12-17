import Experiments.MKBookStudy
import Experiments.MKReadStudy
import Experiments.MKBitsStudy
import Experiments.MKClipStudy
import Experiments.MKRejectStudy
import Experiments.MKStableStudy
import Experiments.MKPushStudy
import Experiments.MKOnceStudy
import Experiments.MKStopStudy
import Experiments.MKCostStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MKBook"] => Experiments.MKBookStudy.run
  | ["MKRead"] => Experiments.MKReadStudy.run
  | ["MKBits"] => Experiments.MKBitsStudy.run
  | ["MKClip"] => Experiments.MKClipStudy.run
  | ["MKReject"] => Experiments.MKRejectStudy.run
  | ["MKStable"] => Experiments.MKStableStudy.run
  | ["MKPush"] => Experiments.MKPushStudy.run
  | ["MKOnce"] => Experiments.MKOnceStudy.run
  | ["MKStop"] => Experiments.MKStopStudy.run
  | ["MKCost"] => Experiments.MKCostStudy.run
  | _ => throw <| IO.userError "Choose MKBook, MKRead, MKBits, MKClip, MKReject, MKStable, MKPush, MKOnce, MKStop, MKCost."
