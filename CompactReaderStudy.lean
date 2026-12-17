import Experiments.OCPriceStudy
import Experiments.OCTotalStudy
import Experiments.OCDrainStudy
import Experiments.OCFlowStudy
import Experiments.OCRecordStudy
import Experiments.OCDeltaStudy
import Experiments.OCDecodeStudy
import Experiments.OCWitnessStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OCPrice"] => Experiments.OCPriceStudy.run
  | ["OCTotal"] => Experiments.OCTotalStudy.run
  | ["OCDrain"] => Experiments.OCDrainStudy.run
  | ["OCFlow"] => Experiments.OCFlowStudy.run
  | ["OCRecord"] => Experiments.OCRecordStudy.run
  | ["OCDelta"] => Experiments.OCDeltaStudy.run
  | ["OCDecode"] => Experiments.OCDecodeStudy.run
  | ["OCWitness"] => Experiments.OCWitnessStudy.run
  | _ => throw <| IO.userError "Choose OCPrice, OCTotal, OCDrain, OCFlow, OCRecord, OCDelta, OCDecode, OCWitness."
