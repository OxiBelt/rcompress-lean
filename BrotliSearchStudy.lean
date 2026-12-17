import Experiments.LWScoreStudy
import Experiments.LWSparseStudy
import Experiments.LWFrameStudy
import Experiments.LWClassStudy
import Experiments.LWBankStudy
import Experiments.LWMaskStudy
import Experiments.LWIndexStudy
import Experiments.LWTightStudy
import Experiments.LWForwardStudy
import Experiments.LWReverseStudy
import Experiments.LWTableStudy
import Experiments.LWBackStudy
import Experiments.LWDualStudy
import Experiments.LWCodeStudy
import Experiments.LWBruteStudy
import Experiments.LWCostStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["LWScore"] => Experiments.LWScoreStudy.run
  | ["LWSparse"] => Experiments.LWSparseStudy.run
  | ["LWFrame"] => Experiments.LWFrameStudy.run
  | ["LWClass"] => Experiments.LWClassStudy.run
  | ["LWBank"] => Experiments.LWBankStudy.run
  | ["LWMask"] => Experiments.LWMaskStudy.run
  | ["LWIndex"] => Experiments.LWIndexStudy.run
  | ["LWTight"] => Experiments.LWTightStudy.run
  | ["LWForward"] => Experiments.LWForwardStudy.run
  | ["LWReverse"] => Experiments.LWReverseStudy.run
  | ["LWTable"] => Experiments.LWTableStudy.run
  | ["LWBack"] => Experiments.LWBackStudy.run
  | ["LWDual"] => Experiments.LWDualStudy.run
  | ["LWCode"] => Experiments.LWCodeStudy.run
  | ["LWBrute"] => Experiments.LWBruteStudy.run
  | ["LWCost"] => Experiments.LWCostStudy.run
  | _ => throw <| IO.userError "Choose LWScore, LWSparse, LWFrame, LWClass, LWBank, LWMask, LWIndex, LWTight, LWForward, LWReverse, LWTable, LWBack, LWDual, LWCode, LWBrute, LWCost."
