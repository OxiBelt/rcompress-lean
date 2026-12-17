import Experiments.MPFamilyStudy
import Experiments.MPGenerateStudy
import Experiments.MPBonusStudy
import Experiments.MPCompactStudy
import Experiments.MPCacheStudy
import Experiments.MPFillStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MPFamily"] => Experiments.MPFamilyStudy.run
  | ["MPGenerate"] => Experiments.MPGenerateStudy.run
  | ["MPBonus"] => Experiments.MPBonusStudy.run
  | ["MPCompact"] => Experiments.MPCompactStudy.run
  | ["MPCache"] => Experiments.MPCacheStudy.run
  | ["MPFill"] => Experiments.MPFillStudy.run
  | _ => throw <| IO.userError "Choose MPFamily, MPGenerate, MPBonus, MPCompact, MPCache, MPFill."
