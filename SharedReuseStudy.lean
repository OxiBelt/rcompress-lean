import Experiments.MHChargeStudy
import Experiments.MHMinStudy
import Experiments.MHAliasStudy
import Experiments.MHOpStudy
import Experiments.MHFlagsStudy
import Experiments.MHInspectStudy
import Experiments.MHRangeStudy
import Experiments.MHSelectStudy
import Experiments.MHObjectStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MHCharge"] => Experiments.MHChargeStudy.run
  | ["MHMin"] => Experiments.MHMinStudy.run
  | ["MHAlias"] => Experiments.MHAliasStudy.run
  | ["MHOp"] => Experiments.MHOpStudy.run
  | ["MHFlags"] => Experiments.MHFlagsStudy.run
  | ["MHInspect"] => Experiments.MHInspectStudy.run
  | ["MHRange"] => Experiments.MHRangeStudy.run
  | ["MHSelect"] => Experiments.MHSelectStudy.run
  | ["MHObject"] => Experiments.MHObjectStudy.run
  | _ => throw <| IO.userError "Choose MHCharge, MHMin, MHAlias, MHOp, MHFlags, MHInspect, MHRange, MHSelect, MHObject."
