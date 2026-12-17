import Experiments.NVTariffStudy
import Experiments.NVLookupStudy
import Experiments.NVPathStudy
import Experiments.NVEdgeStudy
import Experiments.NVPairStudy
import Experiments.NVWindowStudy
import Experiments.NVSlopeStudy
import Experiments.NVWitnessStudy
import Experiments.NVLinesStudy
import Experiments.NVTestStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NVTariff"] => Experiments.NVTariffStudy.run
  | ["NVLookup"] => Experiments.NVLookupStudy.run
  | ["NVPath"] => Experiments.NVPathStudy.run
  | ["NVEdge"] => Experiments.NVEdgeStudy.run
  | ["NVPair"] => Experiments.NVPairStudy.run
  | ["NVWindow"] => Experiments.NVWindowStudy.run
  | ["NVSlope"] => Experiments.NVSlopeStudy.run
  | ["NVWitness"] => Experiments.NVWitnessStudy.run
  | ["NVLines"] => Experiments.NVLinesStudy.run
  | ["NVTest"] => Experiments.NVTestStudy.run
  | _ => throw <| IO.userError "Choose NVTariff, NVLookup, NVPath, NVEdge, NVPair, NVWindow, NVSlope, NVWitness, NVLines, NVTest."
