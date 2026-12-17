import Experiments.NIKeepStudy
import Experiments.NIEmitStudy
import Experiments.NIReadStudy
import Experiments.NISourceStudy
import Experiments.NITransferStudy
import Experiments.NIPatchStudy
import Experiments.NIGuardStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NIKeep"] => Experiments.NIKeepStudy.run
  | ["NIEmit"] => Experiments.NIEmitStudy.run
  | ["NIRead"] => Experiments.NIReadStudy.run
  | ["NISource"] => Experiments.NISourceStudy.run
  | ["NITransfer"] => Experiments.NITransferStudy.run
  | ["NIPatch"] => Experiments.NIPatchStudy.run
  | ["NIGuard"] => Experiments.NIGuardStudy.run
  | _ => throw <| IO.userError "Choose NIKeep, NIEmit, NIRead, NISource, NITransfer, NIPatch, NIGuard."
