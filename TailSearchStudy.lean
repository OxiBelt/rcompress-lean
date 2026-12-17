import Experiments.MPTraceStudy
import Experiments.MPFastStudy
import Experiments.MPRoundsStudy
import Experiments.MPVectorStudy
import Experiments.MPAddressStudy
import Experiments.MPBytesStudy
import Experiments.MPCheckStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MPTrace"] => Experiments.MPTraceStudy.run
  | ["MPFast"] => Experiments.MPFastStudy.run
  | ["MPRounds"] => Experiments.MPRoundsStudy.run
  | ["MPVector"] => Experiments.MPVectorStudy.run
  | ["MPAddress"] => Experiments.MPAddressStudy.run
  | ["MPBytes"] => Experiments.MPBytesStudy.run
  | ["MPCheck"] => Experiments.MPCheckStudy.run
  | _ => throw <| IO.userError "Choose MPTrace, MPFast, MPRounds, MPVector, MPAddress, MPBytes, MPCheck."
