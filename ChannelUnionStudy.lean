import Experiments.OETransitionStudy
import Experiments.OERunStudy
import Experiments.OEFileStudy
import Experiments.OERealStudy
import Experiments.OEResetStudy
import Experiments.OEFeeStudy
import Experiments.OEFoldStudy
import Experiments.OEScopeStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OETransition"] => Experiments.OETransitionStudy.run
  | ["OERun"] => Experiments.OERunStudy.run
  | ["OEFile"] => Experiments.OEFileStudy.run
  | ["OEReal"] => Experiments.OERealStudy.run
  | ["OEReset"] => Experiments.OEResetStudy.run
  | ["OEFee"] => Experiments.OEFeeStudy.run
  | ["OEFold"] => Experiments.OEFoldStudy.run
  | ["OEScope"] => Experiments.OEScopeStudy.run
  | _ => throw <| IO.userError "Choose OETransition, OERun, OEFile, OEReal, OEReset, OEFee, OEFold, OEScope."
