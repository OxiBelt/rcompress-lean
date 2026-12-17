import Experiments.OAPumpStudy
import Experiments.OAGuardStudy
import Experiments.OAFeedStudy
import Experiments.OASpaceStudy
import Experiments.OASplitStudy
import Experiments.OAWireStudy
import Experiments.OASharedStudy
import Experiments.OAStoreStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OAPump"] => Experiments.OAPumpStudy.run
  | ["OAGuard"] => Experiments.OAGuardStudy.run
  | ["OAFeed"] => Experiments.OAFeedStudy.run
  | ["OASpace"] => Experiments.OASpaceStudy.run
  | ["OASplit"] => Experiments.OASplitStudy.run
  | ["OAWire"] => Experiments.OAWireStudy.run
  | ["OAShared"] => Experiments.OASharedStudy.run
  | ["OAStore"] => Experiments.OAStoreStudy.run
  | _ => throw <| IO.userError "Choose OAPump, OAGuard, OAFeed, OASpace, OASplit, OAWire, OAShared, OAStore."
