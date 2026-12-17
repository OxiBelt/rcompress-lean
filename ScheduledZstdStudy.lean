import Experiments.NZHttpStudy
import Experiments.NZPlainStudy
import Experiments.NZFSEStudy
import Experiments.NZHistoryStudy
import Experiments.NZCreditStudy
import Experiments.NZCostStudy
import Experiments.NZCasesStudy
import Experiments.NZStreamStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NZHttp"] => Experiments.NZHttpStudy.run
  | ["NZPlain"] => Experiments.NZPlainStudy.run
  | ["NZFSE"] => Experiments.NZFSEStudy.run
  | ["NZHistory"] => Experiments.NZHistoryStudy.run
  | ["NZCredit"] => Experiments.NZCreditStudy.run
  | ["NZCost"] => Experiments.NZCostStudy.run
  | ["NZCases"] => Experiments.NZCasesStudy.run
  | ["NZStream"] => Experiments.NZStreamStudy.run
  | _ => throw <| IO.userError "Choose NZHttp, NZPlain, NZFSE, NZHistory, NZCredit, NZCost, NZCases, NZStream."
