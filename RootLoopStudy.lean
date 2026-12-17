import Experiments.MTMaskStudy
import Experiments.MTAssessStudy
import Experiments.MTGuardStudy
import Experiments.MTLoopStudy
import Experiments.MTInstallStudy
import Experiments.MTReadStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MTMask"] => Experiments.MTMaskStudy.run
  | ["MTAssess"] => Experiments.MTAssessStudy.run
  | ["MTGuard"] => Experiments.MTGuardStudy.run
  | ["MTLoop"] => Experiments.MTLoopStudy.run
  | ["MTInstall"] => Experiments.MTInstallStudy.run
  | ["MTRead"] => Experiments.MTReadStudy.run
  | _ => throw <| IO.userError "Choose MTMask, MTAssess, MTGuard, MTLoop, MTInstall, MTRead."
