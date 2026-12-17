import Experiments.NMPriceStudy
import Experiments.NMNextStudy
import Experiments.NMInvariantStudy
import Experiments.NMPathStudy
import Experiments.NMLogStudy
import Experiments.NMEventsStudy
import Experiments.NMClampStudy
import Experiments.NMGapStudy
import Experiments.NMProgressStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NMPrice"] => Experiments.NMPriceStudy.run
  | ["NMNext"] => Experiments.NMNextStudy.run
  | ["NMInvariant"] => Experiments.NMInvariantStudy.run
  | ["NMPath"] => Experiments.NMPathStudy.run
  | ["NMLog"] => Experiments.NMLogStudy.run
  | ["NMEvents"] => Experiments.NMEventsStudy.run
  | ["NMClamp"] => Experiments.NMClampStudy.run
  | ["NMGap"] => Experiments.NMGapStudy.run
  | ["NMProgress"] => Experiments.NMProgressStudy.run
  | _ => throw <| IO.userError "Choose NMPrice, NMNext, NMInvariant, NMPath, NMLog, NMEvents, NMClamp, NMGap, NMProgress."
