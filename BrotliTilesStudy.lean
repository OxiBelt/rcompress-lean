import Experiments.MFCodeStudy
import Experiments.MFShapeStudy
import Experiments.MFSetsStudy
import Experiments.MFSortStudy
import Experiments.MFKernelStudy
import Experiments.MFExactStudy
import Experiments.MFLowerStudy
import Experiments.MFCollisionStudy
import Experiments.MFMarkStudy
import Experiments.MFInsideStudy
import Experiments.MFDenseStudy
import Experiments.MFBuildStudy
import Experiments.MFReadStudy
import Experiments.MFFormStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MFCode"] => Experiments.MFCodeStudy.run
  | ["MFShape"] => Experiments.MFShapeStudy.run
  | ["MFSets"] => Experiments.MFSetsStudy.run
  | ["MFSort"] => Experiments.MFSortStudy.run
  | ["MFKernel"] => Experiments.MFKernelStudy.run
  | ["MFExact"] => Experiments.MFExactStudy.run
  | ["MFLower"] => Experiments.MFLowerStudy.run
  | ["MFCollision"] => Experiments.MFCollisionStudy.run
  | ["MFMark"] => Experiments.MFMarkStudy.run
  | ["MFInside"] => Experiments.MFInsideStudy.run
  | ["MFDense"] => Experiments.MFDenseStudy.run
  | ["MFBuild"] => Experiments.MFBuildStudy.run
  | ["MFRead"] => Experiments.MFReadStudy.run
  | ["MFForm"] => Experiments.MFFormStudy.run
  | _ => throw <| IO.userError "Choose MFCode, MFShape, MFSets, MFSort, MFKernel, MFExact, MFLower, MFCollision, MFMark, MFInside, MFDense, MFBuild, MFRead, MFForm."
