import Experiments.OEQueueStudy
import Experiments.OEIntervalStudy
import Experiments.OECutStudy
import Experiments.OETapeStudy
import Experiments.OEBaseStudy
import Experiments.OECursorStudy
import Experiments.OEBoundsStudy
import Experiments.OEPeekStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OEQueue"] => Experiments.OEQueueStudy.run
  | ["OEInterval"] => Experiments.OEIntervalStudy.run
  | ["OECut"] => Experiments.OECutStudy.run
  | ["OETape"] => Experiments.OETapeStudy.run
  | ["OEBase"] => Experiments.OEBaseStudy.run
  | ["OECursor"] => Experiments.OECursorStudy.run
  | ["OEBounds"] => Experiments.OEBoundsStudy.run
  | ["OEPeek"] => Experiments.OEPeekStudy.run
  | _ => throw <| IO.userError "Choose OEQueue, OEInterval, OECut, OETape, OEBase, OECursor, OEBounds, OEPeek."
