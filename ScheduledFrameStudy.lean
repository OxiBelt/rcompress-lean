import Experiments.NZCapStudy
import Experiments.NZOmitStudy
import Experiments.NZRingStudy
import Experiments.NZPartStudy
import Experiments.NZNextStudy
import Experiments.NZReplayStudy
import Experiments.NZFrameStudy
import Experiments.NZFileStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NZCap"] => Experiments.NZCapStudy.run
  | ["NZOmit"] => Experiments.NZOmitStudy.run
  | ["NZRing"] => Experiments.NZRingStudy.run
  | ["NZPart"] => Experiments.NZPartStudy.run
  | ["NZNext"] => Experiments.NZNextStudy.run
  | ["NZReplay"] => Experiments.NZReplayStudy.run
  | ["NZFrame"] => Experiments.NZFrameStudy.run
  | ["NZFile"] => Experiments.NZFileStudy.run
  | _ => throw <| IO.userError "Choose NZCap, NZOmit, NZRing, NZPart, NZNext, NZReplay, NZFrame, NZFile."
