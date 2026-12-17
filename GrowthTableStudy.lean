import Experiments.NNCellStudy
import Experiments.NNProbeStudy
import Experiments.NNScanStudy
import Experiments.NNAppendStudy
import Experiments.NNCursorStudy
import Experiments.NNCarryStudy
import Experiments.NNRunStudy
import Experiments.NNWorkStudy
import Experiments.NNSharpStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NNCell"] => Experiments.NNCellStudy.run
  | ["NNProbe"] => Experiments.NNProbeStudy.run
  | ["NNScan"] => Experiments.NNScanStudy.run
  | ["NNAppend"] => Experiments.NNAppendStudy.run
  | ["NNCursor"] => Experiments.NNCursorStudy.run
  | ["NNCarry"] => Experiments.NNCarryStudy.run
  | ["NNRun"] => Experiments.NNRunStudy.run
  | ["NNWork"] => Experiments.NNWorkStudy.run
  | ["NNSharp"] => Experiments.NNSharpStudy.run
  | _ => throw <| IO.userError "Choose NNCell, NNProbe, NNScan, NNAppend, NNCursor, NNCarry, NNRun, NNWork, NNSharp."
