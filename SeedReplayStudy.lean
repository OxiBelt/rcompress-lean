import Experiments.NELaneStudy
import Experiments.NEModeStudy
import Experiments.NEIssueStudy
import Experiments.NERunStudy
import Experiments.NEBatchStudy
import Experiments.NEFlushStudy
import Experiments.NEStreamStudy
import Experiments.NEMeasureStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NELane"] => Experiments.NELaneStudy.run
  | ["NEMode"] => Experiments.NEModeStudy.run
  | ["NEIssue"] => Experiments.NEIssueStudy.run
  | ["NERun"] => Experiments.NERunStudy.run
  | ["NEBatch"] => Experiments.NEBatchStudy.run
  | ["NEFlush"] => Experiments.NEFlushStudy.run
  | ["NEStream"] => Experiments.NEStreamStudy.run
  | ["NEMeasure"] => Experiments.NEMeasureStudy.run
  | _ => throw <| IO.userError "Choose NELane, NEMode, NEIssue, NERun, NEBatch, NEFlush, NEStream, NEMeasure."
