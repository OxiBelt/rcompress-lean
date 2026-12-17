import Experiments.OABankStudy
import Experiments.OACopyStudy
import Experiments.OACommitStudy
import Experiments.OAFlushStudy
import Experiments.OAEndStudy
import Experiments.OAStateStudy
import Experiments.OAReadStudy
import Experiments.OAHeadStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OABank"] => Experiments.OABankStudy.run
  | ["OACopy"] => Experiments.OACopyStudy.run
  | ["OACommit"] => Experiments.OACommitStudy.run
  | ["OAFlush"] => Experiments.OAFlushStudy.run
  | ["OAEnd"] => Experiments.OAEndStudy.run
  | ["OAState"] => Experiments.OAStateStudy.run
  | ["OARead"] => Experiments.OAReadStudy.run
  | ["OAHead"] => Experiments.OAHeadStudy.run
  | _ => throw <| IO.userError "Choose OABank, OACopy, OACommit, OAFlush, OAEnd, OAState, OARead, OAHead."
