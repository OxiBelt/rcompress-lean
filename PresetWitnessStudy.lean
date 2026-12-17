import Experiments.NAFirstStudy
import Experiments.NABuildStudy
import Experiments.NABestStudy
import Experiments.NAWireStudy
import Experiments.NAGenStudy
import Experiments.NAStrictStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NAFirst"] => Experiments.NAFirstStudy.run
  | ["NABuild"] => Experiments.NABuildStudy.run
  | ["NABest"] => Experiments.NABestStudy.run
  | ["NAWire"] => Experiments.NAWireStudy.run
  | ["NAGen"] => Experiments.NAGenStudy.run
  | ["NAStrict"] => Experiments.NAStrictStudy.run
  | _ => throw <| IO.userError "Choose NAFirst, NABuild, NABest, NAWire, NAGen, NAStrict."
