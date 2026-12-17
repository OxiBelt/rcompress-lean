import Experiments.MOCubeStudy
import Experiments.MOStageStudy
import Experiments.MOHistStudy
import Experiments.MOPassStudy
import Experiments.MOArrayStudy
import Experiments.MOInplaceStudy
import Experiments.MOUniformStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MOCube"] => Experiments.MOCubeStudy.run
  | ["MOStage"] => Experiments.MOStageStudy.run
  | ["MOHist"] => Experiments.MOHistStudy.run
  | ["MOPass"] => Experiments.MOPassStudy.run
  | ["MOArray"] => Experiments.MOArrayStudy.run
  | ["MOInplace"] => Experiments.MOInplaceStudy.run
  | ["MOUniform"] => Experiments.MOUniformStudy.run
  | _ => throw <| IO.userError "Choose MOCube, MOStage, MOHist, MOPass, MOArray, MOInplace, MOUniform."
