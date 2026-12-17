import Experiments.MAAxisStudy
import Experiments.MAInsertStudy
import Experiments.MACoverStudy
import Experiments.MATreeStudy
import Experiments.MAPriceStudy
import Experiments.MASelectStudy
import Experiments.MAGroupStudy
import Experiments.MAAllStudy
import Experiments.MAReadStudy
import Experiments.MAProofStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MAAxis"] => Experiments.MAAxisStudy.run
  | ["MAInsert"] => Experiments.MAInsertStudy.run
  | ["MACover"] => Experiments.MACoverStudy.run
  | ["MATree"] => Experiments.MATreeStudy.run
  | ["MAPrice"] => Experiments.MAPriceStudy.run
  | ["MASelect"] => Experiments.MASelectStudy.run
  | ["MAGroup"] => Experiments.MAGroupStudy.run
  | ["MAAll"] => Experiments.MAAllStudy.run
  | ["MARead"] => Experiments.MAReadStudy.run
  | ["MAProof"] => Experiments.MAProofStudy.run
  | _ => throw <| IO.userError "Choose MAAxis, MAInsert, MACover, MATree, MAPrice, MASelect, MAGroup, MAAll, MARead, MAProof."
