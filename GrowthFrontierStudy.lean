import Experiments.NUPlanStudy
import Experiments.NUFrontStudy
import Experiments.NUListStudy
import Experiments.NUSizeStudy
import Experiments.NUMatchStudy
import Experiments.NUReadStudy
import Experiments.NUCoverStudy
import Experiments.NUShortStudy
import Experiments.NUCasesStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NUPlan"] => Experiments.NUPlanStudy.run
  | ["NUFront"] => Experiments.NUFrontStudy.run
  | ["NUList"] => Experiments.NUListStudy.run
  | ["NUSize"] => Experiments.NUSizeStudy.run
  | ["NUMatch"] => Experiments.NUMatchStudy.run
  | ["NURead"] => Experiments.NUReadStudy.run
  | ["NUCover"] => Experiments.NUCoverStudy.run
  | ["NUShort"] => Experiments.NUShortStudy.run
  | ["NUCases"] => Experiments.NUCasesStudy.run
  | _ => throw <| IO.userError "Choose NUPlan, NUFront, NUList, NUSize, NUMatch, NURead, NUCover, NUShort, NUCases."
