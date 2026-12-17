import Experiments.NXSpaceStudy
import Experiments.NXTotalStudy
import Experiments.NXSplitStudy
import Experiments.NXDecodeStudy
import Experiments.NXFaultStudy
import Experiments.NXSeriesStudy
import Experiments.NXRoundStudy
import Experiments.NXRealStudy
import Experiments.NXForecastStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NXSpace"] => Experiments.NXSpaceStudy.run
  | ["NXTotal"] => Experiments.NXTotalStudy.run
  | ["NXSplit"] => Experiments.NXSplitStudy.run
  | ["NXDecode"] => Experiments.NXDecodeStudy.run
  | ["NXFault"] => Experiments.NXFaultStudy.run
  | ["NXSeries"] => Experiments.NXSeriesStudy.run
  | ["NXRound"] => Experiments.NXRoundStudy.run
  | ["NXReal"] => Experiments.NXRealStudy.run
  | ["NXForecast"] => Experiments.NXForecastStudy.run
  | _ => throw <| IO.userError "Choose NXSpace, NXTotal, NXSplit, NXDecode, NXFault, NXSeries, NXRound, NXReal, NXForecast."
