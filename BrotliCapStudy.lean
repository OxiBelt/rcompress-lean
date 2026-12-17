import Experiments.MGPriceStudy
import Experiments.MGFrontStudy
import Experiments.MGChangeStudy
import Experiments.MGCountStudy
import Experiments.MGSweepStudy
import Experiments.MGPickStudy
import Experiments.MGHardStudy
import Experiments.MGCampaignStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MGPrice"] => Experiments.MGPriceStudy.run
  | ["MGFront"] => Experiments.MGFrontStudy.run
  | ["MGChange"] => Experiments.MGChangeStudy.run
  | ["MGCount"] => Experiments.MGCountStudy.run
  | ["MGSweep"] => Experiments.MGSweepStudy.run
  | ["MGPick"] => Experiments.MGPickStudy.run
  | ["MGHard"] => Experiments.MGHardStudy.run
  | ["MGCampaign"] => Experiments.MGCampaignStudy.run
  | _ => throw <| IO.userError "Choose MGPrice, MGFront, MGChange, MGCount, MGSweep, MGPick, MGHard, MGCampaign."
