import Experiments.NDTaskStudy
import Experiments.NDWireStudy
import Experiments.NDDigestStudy
import Experiments.NDRecoverStudy
import Experiments.NDClassStudy
import Experiments.NDBoundStudy
import Experiments.NDMarkStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NDTask"] => Experiments.NDTaskStudy.run
  | ["NDWire"] => Experiments.NDWireStudy.run
  | ["NDDigest"] => Experiments.NDDigestStudy.run
  | ["NDRecover"] => Experiments.NDRecoverStudy.run
  | ["NDClass"] => Experiments.NDClassStudy.run
  | ["NDBound"] => Experiments.NDBoundStudy.run
  | ["NDMark"] => Experiments.NDMarkStudy.run
  | _ => throw <| IO.userError "Choose NDTask, NDWire, NDDigest, NDRecover, NDClass, NDBound, NDMark."
