import Experiments.NDScreenStudy
import Experiments.NDTransferStudy
import Experiments.NDSelectStudy
import Experiments.NDReadyStudy
import Experiments.NDRejectStudy
import Experiments.NDEndStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NDScreen"] => Experiments.NDScreenStudy.run
  | ["NDTransfer"] => Experiments.NDTransferStudy.run
  | ["NDSelect"] => Experiments.NDSelectStudy.run
  | ["NDReady"] => Experiments.NDReadyStudy.run
  | ["NDReject"] => Experiments.NDRejectStudy.run
  | ["NDEnd"] => Experiments.NDEndStudy.run
  | _ => throw <| IO.userError "Choose NDScreen, NDTransfer, NDSelect, NDReady, NDReject, NDEnd."
