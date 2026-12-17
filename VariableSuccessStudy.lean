import Experiments.NGOffsetStudy
import Experiments.NGInvertStudy
import Experiments.NGCardStudy
import Experiments.NGNormalizeStudy
import Experiments.NGShapeStudy
import Experiments.NGNumberStudy
import Experiments.NGDecodeStudy
import Experiments.NGLowerStudy
import Experiments.NGWidthStudy
import Experiments.NGDeltaStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NGOffset"] => Experiments.NGOffsetStudy.run
  | ["NGInvert"] => Experiments.NGInvertStudy.run
  | ["NGCard"] => Experiments.NGCardStudy.run
  | ["NGNormalize"] => Experiments.NGNormalizeStudy.run
  | ["NGShape"] => Experiments.NGShapeStudy.run
  | ["NGNumber"] => Experiments.NGNumberStudy.run
  | ["NGDecode"] => Experiments.NGDecodeStudy.run
  | ["NGLower"] => Experiments.NGLowerStudy.run
  | ["NGWidth"] => Experiments.NGWidthStudy.run
  | ["NGDelta"] => Experiments.NGDeltaStudy.run
  | _ => throw <| IO.userError "Choose NGOffset, NGInvert, NGCard, NGNormalize, NGShape, NGNumber, NGDecode, NGLower, NGWidth, NGDelta."
