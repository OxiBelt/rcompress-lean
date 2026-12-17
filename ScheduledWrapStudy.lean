import Experiments.NYGzipStudy
import Experiments.NYManyStudy
import Experiments.NYZlibStudy
import Experiments.NYPresetStudy
import Experiments.NYMetadataStudy
import Experiments.NYDynamicStudy
import Experiments.NYControlsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NYGzip"] => Experiments.NYGzipStudy.run
  | ["NYMany"] => Experiments.NYManyStudy.run
  | ["NYZlib"] => Experiments.NYZlibStudy.run
  | ["NYPreset"] => Experiments.NYPresetStudy.run
  | ["NYMetadata"] => Experiments.NYMetadataStudy.run
  | ["NYDynamic"] => Experiments.NYDynamicStudy.run
  | ["NYControls"] => Experiments.NYControlsStudy.run
  | _ => throw <| IO.userError "Choose NYGzip, NYMany, NYZlib, NYPreset, NYMetadata, NYDynamic, NYControls."
