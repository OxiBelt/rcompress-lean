import Experiments.MSPageStudy
import Experiments.MSGridStudy
import Experiments.MSReduceStudy
import Experiments.MSOneStudy
import Experiments.MSShiftStudy
import Experiments.MSExactStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MSPage"] => Experiments.MSPageStudy.run
  | ["MSGrid"] => Experiments.MSGridStudy.run
  | ["MSReduce"] => Experiments.MSReduceStudy.run
  | ["MSOne"] => Experiments.MSOneStudy.run
  | ["MSShift"] => Experiments.MSShiftStudy.run
  | ["MSExact"] => Experiments.MSExactStudy.run
  | _ => throw <| IO.userError "Choose MSPage, MSGrid, MSReduce, MSOne, MSShift, MSExact."
