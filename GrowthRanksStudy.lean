import Experiments.NPCountStudy
import Experiments.NPRankStudy
import Experiments.NPReadStudy
import Experiments.NPReplayStudy
import Experiments.NPSolveStudy
import Experiments.NPMemoryStudy
import Experiments.NPTimeStudy
import Experiments.NPFrontStudy
import Experiments.NPChoiceStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NPCount"] => Experiments.NPCountStudy.run
  | ["NPRank"] => Experiments.NPRankStudy.run
  | ["NPRead"] => Experiments.NPReadStudy.run
  | ["NPReplay"] => Experiments.NPReplayStudy.run
  | ["NPSolve"] => Experiments.NPSolveStudy.run
  | ["NPMemory"] => Experiments.NPMemoryStudy.run
  | ["NPTime"] => Experiments.NPTimeStudy.run
  | ["NPFront"] => Experiments.NPFrontStudy.run
  | ["NPChoice"] => Experiments.NPChoiceStudy.run
  | _ => throw <| IO.userError "Choose NPCount, NPRank, NPRead, NPReplay, NPSolve, NPMemory, NPTime, NPFront, NPChoice."
