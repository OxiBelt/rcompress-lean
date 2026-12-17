import Experiments.MQLiveStudy
import Experiments.MQCountStudy
import Experiments.MQEqualStudy
import Experiments.MQFewerStudy
import Experiments.MQLimitsStudy
import Experiments.MQStandardStudy
import Experiments.MQDeployStudy
import Experiments.MQEvaluateStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["MQLive"] => Experiments.MQLiveStudy.run
  | ["MQCount"] => Experiments.MQCountStudy.run
  | ["MQEqual"] => Experiments.MQEqualStudy.run
  | ["MQFewer"] => Experiments.MQFewerStudy.run
  | ["MQLimits"] => Experiments.MQLimitsStudy.run
  | ["MQStandard"] => Experiments.MQStandardStudy.run
  | ["MQDeploy"] => Experiments.MQDeployStudy.run
  | ["MQEvaluate"] => Experiments.MQEvaluateStudy.run
  | _ => throw <| IO.userError "Choose MQLive, MQCount, MQEqual, MQFewer, MQLimits, MQStandard, MQDeploy, MQEvaluate."
