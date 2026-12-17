import Experiments.OEPipeStudy
import Experiments.OEServeStudy
import Experiments.OEStepStudy
import Experiments.OECloseStudy
import Experiments.OESpaceStudy
import Experiments.OEWorkStudy
import Experiments.OEStartStudy
import Experiments.OEDecodeStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OEPipe"] => Experiments.OEPipeStudy.run
  | ["OEServe"] => Experiments.OEServeStudy.run
  | ["OEStep"] => Experiments.OEStepStudy.run
  | ["OEClose"] => Experiments.OECloseStudy.run
  | ["OESpace"] => Experiments.OESpaceStudy.run
  | ["OEWork"] => Experiments.OEWorkStudy.run
  | ["OEStart"] => Experiments.OEStartStudy.run
  | ["OEDecode"] => Experiments.OEDecodeStudy.run
  | _ => throw <| IO.userError "Choose OEPipe, OEServe, OEStep, OEClose, OESpace, OEWork, OEStart, OEDecode."
