import Experiments.MPPointStudy
import Experiments.MPAnchorsStudy
import Experiments.MPGapStudy
import Experiments.MPSelectStudy
import Experiments.MPCliffStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MPPoint"] => Experiments.MPPointStudy.run
  | ["MPAnchors"] => Experiments.MPAnchorsStudy.run
  | ["MPGap"] => Experiments.MPGapStudy.run
  | ["MPSelect"] => Experiments.MPSelectStudy.run
  | ["MPCliff"] => Experiments.MPCliffStudy.run
  | _ => throw <| IO.userError "Choose MPPoint, MPAnchors, MPGap, MPSelect, MPCliff."
