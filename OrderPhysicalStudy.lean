import Experiments.MNRankStudy
import Experiments.MNFlatStudy
import Experiments.MNWireStudy
import Experiments.MNBookStudy
import Experiments.MNVerifyStudy
import Experiments.MNWideStudy
import Experiments.MNSizesStudy
import Experiments.MNStandardStudy
import Experiments.MNSuiteStudy
import Experiments.MNTestsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MNRank"] => Experiments.MNRankStudy.run
  | ["MNFlat"] => Experiments.MNFlatStudy.run
  | ["MNWire"] => Experiments.MNWireStudy.run
  | ["MNBook"] => Experiments.MNBookStudy.run
  | ["MNVerify"] => Experiments.MNVerifyStudy.run
  | ["MNWide"] => Experiments.MNWideStudy.run
  | ["MNSizes"] => Experiments.MNSizesStudy.run
  | ["MNStandard"] => Experiments.MNStandardStudy.run
  | ["MNSuite"] => Experiments.MNSuiteStudy.run
  | ["MNTests"] => Experiments.MNTestsStudy.run
  | _ => throw <| IO.userError "Choose MNRank, MNFlat, MNWire, MNBook, MNVerify, MNWide, MNSizes, MNStandard, MNSuite, MNTests."
