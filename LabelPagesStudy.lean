import Experiments.MLBandsStudy
import Experiments.MLTotalStudy
import Experiments.MLCodecStudy
import Experiments.MLLoadStudy
import Experiments.MLMapStudy
import Experiments.MLPriceStudy
import Experiments.MLFewStudy
import Experiments.MLProbeStudy
import Experiments.MLWordStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MLBands"] => Experiments.MLBandsStudy.run
  | ["MLTotal"] => Experiments.MLTotalStudy.run
  | ["MLCodec"] => Experiments.MLCodecStudy.run
  | ["MLLoad"] => Experiments.MLLoadStudy.run
  | ["MLMap"] => Experiments.MLMapStudy.run
  | ["MLPrice"] => Experiments.MLPriceStudy.run
  | ["MLFew"] => Experiments.MLFewStudy.run
  | ["MLProbe"] => Experiments.MLProbeStudy.run
  | ["MLWord"] => Experiments.MLWordStudy.run
  | _ => throw <| IO.userError "Choose MLBands, MLTotal, MLCodec, MLLoad, MLMap, MLPrice, MLFew, MLProbe, MLWord."
