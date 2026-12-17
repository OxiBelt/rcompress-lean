import Experiments.NYPolicyStudy
import Experiments.NYSeedStudy
import Experiments.NYSplitStudy
import Experiments.NYLastStudy
import Experiments.NYRunStudy
import Experiments.NYExpandStudy
import Experiments.NYRawStudy
import Experiments.NYReadStudy
import Experiments.NYWriterStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NYPolicy"] => Experiments.NYPolicyStudy.run
  | ["NYSeed"] => Experiments.NYSeedStudy.run
  | ["NYSplit"] => Experiments.NYSplitStudy.run
  | ["NYLast"] => Experiments.NYLastStudy.run
  | ["NYRun"] => Experiments.NYRunStudy.run
  | ["NYExpand"] => Experiments.NYExpandStudy.run
  | ["NYRaw"] => Experiments.NYRawStudy.run
  | ["NYRead"] => Experiments.NYReadStudy.run
  | ["NYWriter"] => Experiments.NYWriterStudy.run
  | _ => throw <| IO.userError "Choose NYPolicy, NYSeed, NYSplit, NYLast, NYRun, NYExpand, NYRaw, NYRead, NYWriter."
