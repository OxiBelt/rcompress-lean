import Experiments.NOBaseStudy
import Experiments.NOFinalStudy
import Experiments.NOBarrierStudy
import Experiments.NOClassificationStudy
import Experiments.NOFailureStudy
import Experiments.NODoubleStudy
import Experiments.NOClosedStudy
import Experiments.NOOnesStudy
import Experiments.NOSweepStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NOBase"] => Experiments.NOBaseStudy.run
  | ["NOFinal"] => Experiments.NOFinalStudy.run
  | ["NOBarrier"] => Experiments.NOBarrierStudy.run
  | ["NOClassification"] => Experiments.NOClassificationStudy.run
  | ["NOFailure"] => Experiments.NOFailureStudy.run
  | ["NODouble"] => Experiments.NODoubleStudy.run
  | ["NOClosed"] => Experiments.NOClosedStudy.run
  | ["NOOnes"] => Experiments.NOOnesStudy.run
  | ["NOSweep"] => Experiments.NOSweepStudy.run
  | _ => throw <| IO.userError "Choose NOBase, NOFinal, NOBarrier, NOClassification, NOFailure, NODouble, NOClosed, NOOnes, NOSweep."
