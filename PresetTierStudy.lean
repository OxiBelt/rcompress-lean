import Experiments.NBRankStudy
import Experiments.NBWindowStudy
import Experiments.NBCompareStudy
import Experiments.NBTestStudy
import Experiments.NBWitnessStudy
import Experiments.NBMinimumStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NBRank"] => Experiments.NBRankStudy.run
  | ["NBWindow"] => Experiments.NBWindowStudy.run
  | ["NBCompare"] => Experiments.NBCompareStudy.run
  | ["NBTest"] => Experiments.NBTestStudy.run
  | ["NBWitness"] => Experiments.NBWitnessStudy.run
  | ["NBMinimum"] => Experiments.NBMinimumStudy.run
  | _ => throw <| IO.userError "Choose NBRank, NBWindow, NBCompare, NBTest, NBWitness, NBMinimum."
