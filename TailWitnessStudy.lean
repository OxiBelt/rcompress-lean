import Experiments.MPBadStudy
import Experiments.MPMinorStudy
import Experiments.MPSharpStudy
import Experiments.MPTightStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MPBad"] => Experiments.MPBadStudy.run
  | ["MPMinor"] => Experiments.MPMinorStudy.run
  | ["MPSharp"] => Experiments.MPSharpStudy.run
  | ["MPTight"] => Experiments.MPTightStudy.run
  | _ => throw <| IO.userError "Choose MPBad, MPMinor, MPSharp, MPTight."
