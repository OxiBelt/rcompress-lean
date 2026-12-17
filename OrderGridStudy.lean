import Experiments.MMSetStudy
import Experiments.MMReduceStudy
import Experiments.MMScoreStudy
import Experiments.MMOptimalStudy
import Experiments.MMGridStudy
import Experiments.MMLimitStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MMSet"] => Experiments.MMSetStudy.run
  | ["MMReduce"] => Experiments.MMReduceStudy.run
  | ["MMScore"] => Experiments.MMScoreStudy.run
  | ["MMOptimal"] => Experiments.MMOptimalStudy.run
  | ["MMGrid"] => Experiments.MMGridStudy.run
  | ["MMLimit"] => Experiments.MMLimitStudy.run
  | _ => throw <| IO.userError "Choose MMSet, MMReduce, MMScore, MMOptimal, MMGrid, MMLimit."
