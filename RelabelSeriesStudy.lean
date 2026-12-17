import Experiments.NIDictStudy
import Experiments.NIAliasStudy
import Experiments.NIRawStudy
import Experiments.NIFrameStudy
import Experiments.NIListStudy
import Experiments.NIStreamStudy
import Experiments.NIMinStudy
import Experiments.NITrailStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NIDict"] => Experiments.NIDictStudy.run
  | ["NIAlias"] => Experiments.NIAliasStudy.run
  | ["NIRaw"] => Experiments.NIRawStudy.run
  | ["NIFrame"] => Experiments.NIFrameStudy.run
  | ["NIList"] => Experiments.NIListStudy.run
  | ["NIStream"] => Experiments.NIStreamStudy.run
  | ["NIMin"] => Experiments.NIMinStudy.run
  | ["NITrail"] => Experiments.NITrailStudy.run
  | _ => throw <| IO.userError "Choose NIDict, NIAlias, NIRaw, NIFrame, NIList, NIStream, NIMin, NITrail."
