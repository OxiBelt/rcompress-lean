import Experiments.MTBoundStudy
import Experiments.MTMeterStudy
import Experiments.MTTradeStudy
import Experiments.MTBenchStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MTBound"] => Experiments.MTBoundStudy.run
  | ["MTMeter"] => Experiments.MTMeterStudy.run
  | ["MTTrade"] => Experiments.MTTradeStudy.run
  | ["MTBench"] => Experiments.MTBenchStudy.run
  | _ => throw <| IO.userError "Choose MTBound, MTMeter, MTTrade, MTBench."
