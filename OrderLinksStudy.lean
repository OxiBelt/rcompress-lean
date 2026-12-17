import Experiments.MMTraceStudy
import Experiments.MMEqualStudy
import Experiments.MMDirectStudy
import Experiments.MMVerifyStudy
import Experiments.MMBoundStudy
import Experiments.MMCompactStudy
import Experiments.MMEvalStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MMTrace"] => Experiments.MMTraceStudy.run
  | ["MMEqual"] => Experiments.MMEqualStudy.run
  | ["MMDirect"] => Experiments.MMDirectStudy.run
  | ["MMVerify"] => Experiments.MMVerifyStudy.run
  | ["MMBound"] => Experiments.MMBoundStudy.run
  | ["MMCompact"] => Experiments.MMCompactStudy.run
  | ["MMEval"] => Experiments.MMEvalStudy.run
  | _ => throw <| IO.userError "Choose MMTrace, MMEqual, MMDirect, MMVerify, MMBound, MMCompact, MMEval."
