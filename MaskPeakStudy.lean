import Experiments.MJLastStudy
import Experiments.MJSkipStudy
import Experiments.MJLeanStudy
import Experiments.MJPathStudy
import Experiments.MJMaxStudy
import Experiments.MJRealStudy
import Experiments.MJGuardStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MJLast"] => Experiments.MJLastStudy.run
  | ["MJSkip"] => Experiments.MJSkipStudy.run
  | ["MJLean"] => Experiments.MJLeanStudy.run
  | ["MJPath"] => Experiments.MJPathStudy.run
  | ["MJMax"] => Experiments.MJMaxStudy.run
  | ["MJReal"] => Experiments.MJRealStudy.run
  | ["MJGuard"] => Experiments.MJGuardStudy.run
  | _ => throw <| IO.userError "Choose MJLast, MJSkip, MJLean, MJPath, MJMax, MJReal, MJGuard."
