import Experiments.NAViewStudy
import Experiments.NAFixedStudy
import Experiments.NAGetStudy
import Experiments.NARadiusStudy
import Experiments.NACostStudy
import Experiments.NAStepStudy
import Experiments.NARawStudy
import Experiments.NADiffStudy
import Experiments.NAIffStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NAView"] => Experiments.NAViewStudy.run
  | ["NAFixed"] => Experiments.NAFixedStudy.run
  | ["NAGet"] => Experiments.NAGetStudy.run
  | ["NARadius"] => Experiments.NARadiusStudy.run
  | ["NACost"] => Experiments.NACostStudy.run
  | ["NAStep"] => Experiments.NAStepStudy.run
  | ["NARaw"] => Experiments.NARawStudy.run
  | ["NADiff"] => Experiments.NADiffStudy.run
  | ["NAIff"] => Experiments.NAIffStudy.run
  | _ => throw <| IO.userError "Choose NAView, NAFixed, NAGet, NARadius, NACost, NAStep, NARaw, NADiff, NAIff."
