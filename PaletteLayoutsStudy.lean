import Experiments.MKPackStudy
import Experiments.MKFixStudy
import Experiments.MKFieldStudy
import Experiments.MKModeStudy
import Experiments.MKTradeStudy
import Experiments.MKIndexStudy
import Experiments.MKSourceStudy
import Experiments.MKDecodeStudy
import Experiments.MKProofStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MKPack"] => Experiments.MKPackStudy.run
  | ["MKFix"] => Experiments.MKFixStudy.run
  | ["MKField"] => Experiments.MKFieldStudy.run
  | ["MKMode"] => Experiments.MKModeStudy.run
  | ["MKTrade"] => Experiments.MKTradeStudy.run
  | ["MKIndex"] => Experiments.MKIndexStudy.run
  | ["MKSource"] => Experiments.MKSourceStudy.run
  | ["MKDecode"] => Experiments.MKDecodeStudy.run
  | ["MKProof"] => Experiments.MKProofStudy.run
  | _ => throw <| IO.userError "Choose MKPack, MKFix, MKField, MKMode, MKTrade, MKIndex, MKSource, MKDecode, MKProof."
