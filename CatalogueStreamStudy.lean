import Experiments.NHFaultStudy
import Experiments.NHSealStudy
import Experiments.NHFrameStudy
import Experiments.NHSeriesStudy
import Experiments.NHStepStudy
import Experiments.NHReportStudy
import Experiments.NHEchoStudy
import Experiments.NHSubStudy
import Experiments.NHControlStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NHFault"] => Experiments.NHFaultStudy.run
  | ["NHSeal"] => Experiments.NHSealStudy.run
  | ["NHFrame"] => Experiments.NHFrameStudy.run
  | ["NHSeries"] => Experiments.NHSeriesStudy.run
  | ["NHStep"] => Experiments.NHStepStudy.run
  | ["NHReport"] => Experiments.NHReportStudy.run
  | ["NHEcho"] => Experiments.NHEchoStudy.run
  | ["NHSub"] => Experiments.NHSubStudy.run
  | ["NHControl"] => Experiments.NHControlStudy.run
  | _ => throw <| IO.userError "Choose NHFault, NHSeal, NHFrame, NHSeries, NHStep, NHReport, NHEcho, NHSub, NHControl."
