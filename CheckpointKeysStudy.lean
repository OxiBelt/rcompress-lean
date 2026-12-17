import Experiments.NFResidualStudy
import Experiments.NFSpanStudy
import Experiments.NFAddressStudy
import Experiments.NFCountStudy
import Experiments.NFSharpStudy
import Experiments.NFKeysStudy
import Experiments.NFRestoreStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NFResidual"] => Experiments.NFResidualStudy.run
  | ["NFSpan"] => Experiments.NFSpanStudy.run
  | ["NFAddress"] => Experiments.NFAddressStudy.run
  | ["NFCount"] => Experiments.NFCountStudy.run
  | ["NFSharp"] => Experiments.NFSharpStudy.run
  | ["NFKeys"] => Experiments.NFKeysStudy.run
  | ["NFRestore"] => Experiments.NFRestoreStudy.run
  | _ => throw <| IO.userError "Choose NFResidual, NFSpan, NFAddress, NFCount, NFSharp, NFKeys, NFRestore."
