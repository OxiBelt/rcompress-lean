import Experiments.NCAnswerStudy
import Experiments.NCFoldStudy
import Experiments.NCOracleStudy
import Experiments.NCOpenStudy
import Experiments.NCDemandStudy
import Experiments.NCImageStudy
import Experiments.NCIdentStudy
import Experiments.NCRefStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NCAnswer"] => Experiments.NCAnswerStudy.run
  | ["NCFold"] => Experiments.NCFoldStudy.run
  | ["NCOracle"] => Experiments.NCOracleStudy.run
  | ["NCOpen"] => Experiments.NCOpenStudy.run
  | ["NCDemand"] => Experiments.NCDemandStudy.run
  | ["NCImage"] => Experiments.NCImageStudy.run
  | ["NCIdent"] => Experiments.NCIdentStudy.run
  | ["NCRef"] => Experiments.NCRefStudy.run
  | _ => throw <| IO.userError "Choose NCAnswer, NCFold, NCOracle, NCOpen, NCDemand, NCImage, NCIdent, NCRef."
