import Experiments.NAHeaderStudy
import Experiments.NAShortStudy
import Experiments.NASwapStudy
import Experiments.NAProbeStudy
import Experiments.NAWrapStudy
import Experiments.NAFindStudy
import Experiments.NAClassStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NAHeader"] => Experiments.NAHeaderStudy.run
  | ["NAShort"] => Experiments.NAShortStudy.run
  | ["NASwap"] => Experiments.NASwapStudy.run
  | ["NAProbe"] => Experiments.NAProbeStudy.run
  | ["NAWrap"] => Experiments.NAWrapStudy.run
  | ["NAFind"] => Experiments.NAFindStudy.run
  | ["NAClass"] => Experiments.NAClassStudy.run
  | _ => throw <| IO.userError "Choose NAHeader, NAShort, NASwap, NAProbe, NAWrap, NAFind, NAClass."
