import Experiments.LYGroupStudy
import Experiments.LYOnceStudy
import Experiments.LYShareStudy
import Experiments.LYEntryStudy
import Experiments.LYPlanStudy
import Experiments.LYProofStudy
import Experiments.LYBookStudy
import Experiments.LYPriceStudy
import Experiments.LYResultStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["LYGroup"] => Experiments.LYGroupStudy.run
  | ["LYOnce"] => Experiments.LYOnceStudy.run
  | ["LYShare"] => Experiments.LYShareStudy.run
  | ["LYEntry"] => Experiments.LYEntryStudy.run
  | ["LYPlan"] => Experiments.LYPlanStudy.run
  | ["LYProof"] => Experiments.LYProofStudy.run
  | ["LYBook"] => Experiments.LYBookStudy.run
  | ["LYPrice"] => Experiments.LYPriceStudy.run
  | ["LYResult"] => Experiments.LYResultStudy.run
  | _ => throw <| IO.userError "Choose LYGroup, LYOnce, LYShare, LYEntry, LYPlan, LYProof, LYBook, LYPrice, LYResult."
