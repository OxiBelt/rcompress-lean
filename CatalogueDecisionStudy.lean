import Experiments.NCGroupStudy
import Experiments.NCSoloStudy
import Experiments.NCGateStudy
import Experiments.NCDecodeStudy
import Experiments.NCDataStudy
import Experiments.NCAlignedStudy
import Experiments.NCSplitStudy
import Experiments.NCCorpusStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NCGroup"] => Experiments.NCGroupStudy.run
  | ["NCSolo"] => Experiments.NCSoloStudy.run
  | ["NCGate"] => Experiments.NCGateStudy.run
  | ["NCDecode"] => Experiments.NCDecodeStudy.run
  | ["NCData"] => Experiments.NCDataStudy.run
  | ["NCAligned"] => Experiments.NCAlignedStudy.run
  | ["NCSplit"] => Experiments.NCSplitStudy.run
  | ["NCCorpus"] => Experiments.NCCorpusStudy.run
  | _ => throw <| IO.userError "Choose NCGroup, NCSolo, NCGate, NCDecode, NCData, NCAligned, NCSplit, NCCorpus."
