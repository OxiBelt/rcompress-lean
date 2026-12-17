import Experiments.NFFullStudy
import Experiments.NFFutureStudy
import Experiments.NFRawStudy
import Experiments.NFWitnessStudy
import Experiments.NFChoiceStudy
import Experiments.NFSampleStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NFFull"] => Experiments.NFFullStudy.run
  | ["NFFuture"] => Experiments.NFFutureStudy.run
  | ["NFRaw"] => Experiments.NFRawStudy.run
  | ["NFWitness"] => Experiments.NFWitnessStudy.run
  | ["NFChoice"] => Experiments.NFChoiceStudy.run
  | ["NFSample"] => Experiments.NFSampleStudy.run
  | _ => throw <| IO.userError "Choose NFFull, NFFuture, NFRaw, NFWitness, NFChoice, NFSample."
