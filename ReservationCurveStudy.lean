import Experiments.NMIndexStudy
import Experiments.NMImpossibleStudy
import Experiments.NMUniversalStudy
import Experiments.NMWinnerStudy
import Experiments.NMTariffStudy
import Experiments.NMSlopeStudy
import Experiments.NMOptimalStudy
import Experiments.NMSharpStudy
import Experiments.NMControlStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NMIndex"] => Experiments.NMIndexStudy.run
  | ["NMImpossible"] => Experiments.NMImpossibleStudy.run
  | ["NMUniversal"] => Experiments.NMUniversalStudy.run
  | ["NMWinner"] => Experiments.NMWinnerStudy.run
  | ["NMTariff"] => Experiments.NMTariffStudy.run
  | ["NMSlope"] => Experiments.NMSlopeStudy.run
  | ["NMOptimal"] => Experiments.NMOptimalStudy.run
  | ["NMSharp"] => Experiments.NMSharpStudy.run
  | ["NMControl"] => Experiments.NMControlStudy.run
  | _ => throw <| IO.userError "Choose NMIndex, NMImpossible, NMUniversal, NMWinner, NMTariff, NMSlope, NMOptimal, NMSharp, NMControl."
