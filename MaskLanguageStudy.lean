import Experiments.MIHeadStudy
import Experiments.MIEdgeStudy
import Experiments.MIRealStudy
import Experiments.MIListStudy
import Experiments.MIUniqueStudy
import Experiments.MICountStudy
import Experiments.MIGridStudy
import Experiments.MILinearStudy
import Experiments.MIExactStudy
import Experiments.MIWidthStudy
import Experiments.MIJointStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MIHead"] => Experiments.MIHeadStudy.run
  | ["MIEdge"] => Experiments.MIEdgeStudy.run
  | ["MIReal"] => Experiments.MIRealStudy.run
  | ["MIList"] => Experiments.MIListStudy.run
  | ["MIUnique"] => Experiments.MIUniqueStudy.run
  | ["MICount"] => Experiments.MICountStudy.run
  | ["MIGrid"] => Experiments.MIGridStudy.run
  | ["MILinear"] => Experiments.MILinearStudy.run
  | ["MIExact"] => Experiments.MIExactStudy.run
  | ["MIWidth"] => Experiments.MIWidthStudy.run
  | ["MIJoint"] => Experiments.MIJointStudy.run
  | _ => throw <| IO.userError "Choose MIHead, MIEdge, MIReal, MIList, MIUnique, MICount, MIGrid, MILinear, MIExact, MIWidth, MIJoint."
