import Experiments.MKAliasStudy
import Experiments.MKAssignStudy
import Experiments.MKSharedStudy
import Experiments.MKLedgerStudy
import Experiments.MKTierStudy
import Experiments.MKAllStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MKAlias"] => Experiments.MKAliasStudy.run
  | ["MKAssign"] => Experiments.MKAssignStudy.run
  | ["MKShared"] => Experiments.MKSharedStudy.run
  | ["MKLedger"] => Experiments.MKLedgerStudy.run
  | ["MKTier"] => Experiments.MKTierStudy.run
  | ["MKAll"] => Experiments.MKAllStudy.run
  | _ => throw <| IO.userError "Choose MKAlias, MKAssign, MKShared, MKLedger, MKTier, MKAll."
