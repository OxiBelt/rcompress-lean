import Experiments.LZLocalStudy
import Experiments.LZGainStudy
import Experiments.LZOptStudy
import Experiments.LZAllStudy
import Experiments.LZOrdStudy
import Experiments.LZTurnStudy
import Experiments.LZWideStudy
import Experiments.LZRiseStudy
import Experiments.LZReturnStudy
import Experiments.LZShapeStudy
import Experiments.LZTieStudy
import Experiments.LZBothStudy
import Experiments.LZTestStudy
import Experiments.LZPayloadStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["LZLocal"] => Experiments.LZLocalStudy.run
  | ["LZGain"] => Experiments.LZGainStudy.run
  | ["LZOpt"] => Experiments.LZOptStudy.run
  | ["LZAll"] => Experiments.LZAllStudy.run
  | ["LZOrd"] => Experiments.LZOrdStudy.run
  | ["LZTurn"] => Experiments.LZTurnStudy.run
  | ["LZWide"] => Experiments.LZWideStudy.run
  | ["LZRise"] => Experiments.LZRiseStudy.run
  | ["LZReturn"] => Experiments.LZReturnStudy.run
  | ["LZShape"] => Experiments.LZShapeStudy.run
  | ["LZTie"] => Experiments.LZTieStudy.run
  | ["LZBoth"] => Experiments.LZBothStudy.run
  | ["LZTest"] => Experiments.LZTestStudy.run
  | ["LZPayload"] => Experiments.LZPayloadStudy.run
  | _ => throw <| IO.userError "Choose LZLocal, LZGain, LZOpt, LZAll, LZOrd, LZTurn, LZWide, LZRise, LZReturn, LZShape, LZTie, LZBoth, LZTest, LZPayload."
