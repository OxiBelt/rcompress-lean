import Experiments.NEFillStudy
import Experiments.NEClipStudy
import Experiments.NEInitStudy
import Experiments.NEForgeStudy
import Experiments.NEBudgetStudy
import Experiments.NEPackStudy
import Experiments.NEReachStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NEFill"] => Experiments.NEFillStudy.run
  | ["NEClip"] => Experiments.NEClipStudy.run
  | ["NEInit"] => Experiments.NEInitStudy.run
  | ["NEForge"] => Experiments.NEForgeStudy.run
  | ["NEBudget"] => Experiments.NEBudgetStudy.run
  | ["NEPack"] => Experiments.NEPackStudy.run
  | ["NEReach"] => Experiments.NEReachStudy.run
  | _ => throw <| IO.userError "Choose NEFill, NEClip, NEInit, NEForge, NEBudget, NEPack, NEReach."
