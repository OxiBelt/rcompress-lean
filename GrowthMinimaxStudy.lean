import Experiments.NSQueryStudy
import Experiments.NSFeasibleStudy
import Experiments.NSOnlineStudy
import Experiments.NSStrongStudy
import Experiments.NSClassStudy
import Experiments.NSPriceStudy
import Experiments.NSWinStudy
import Experiments.NSConflictStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NSQuery"] => Experiments.NSQueryStudy.run
  | ["NSFeasible"] => Experiments.NSFeasibleStudy.run
  | ["NSOnline"] => Experiments.NSOnlineStudy.run
  | ["NSStrong"] => Experiments.NSStrongStudy.run
  | ["NSClass"] => Experiments.NSClassStudy.run
  | ["NSPrice"] => Experiments.NSPriceStudy.run
  | ["NSWin"] => Experiments.NSWinStudy.run
  | ["NSConflict"] => Experiments.NSConflictStudy.run
  | _ => throw <| IO.userError "Choose NSQuery, NSFeasible, NSOnline, NSStrong, NSClass, NSPrice, NSWin, NSConflict."
