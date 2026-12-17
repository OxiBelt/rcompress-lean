import Experiments.NKLastStudy
import Experiments.NKFootStudy
import Experiments.NKStateStudy
import Experiments.NKAnswerStudy
import Experiments.NKTagsStudy
import Experiments.NKTagCountStudy
import Experiments.NKCheckStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NKLast"] => Experiments.NKLastStudy.run
  | ["NKFoot"] => Experiments.NKFootStudy.run
  | ["NKState"] => Experiments.NKStateStudy.run
  | ["NKAnswer"] => Experiments.NKAnswerStudy.run
  | ["NKTags"] => Experiments.NKTagsStudy.run
  | ["NKTagCount"] => Experiments.NKTagCountStudy.run
  | ["NKCheck"] => Experiments.NKCheckStudy.run
  | _ => throw <| IO.userError "Choose NKLast, NKFoot, NKState, NKAnswer, NKTags, NKTagCount, NKCheck."
