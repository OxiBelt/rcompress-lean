import Experiments.NGSurveyStudy
import Experiments.NGAdmitStudy
import Experiments.NGValidStudy
import Experiments.NGRejectStudy
import Experiments.NGLabelStudy
import Experiments.NGCenterStudy
import Experiments.NGMinimumStudy
import Experiments.NGFormulaStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NGSurvey"] => Experiments.NGSurveyStudy.run
  | ["NGAdmit"] => Experiments.NGAdmitStudy.run
  | ["NGValid"] => Experiments.NGValidStudy.run
  | ["NGReject"] => Experiments.NGRejectStudy.run
  | ["NGLabel"] => Experiments.NGLabelStudy.run
  | ["NGCenter"] => Experiments.NGCenterStudy.run
  | ["NGMinimum"] => Experiments.NGMinimumStudy.run
  | ["NGFormula"] => Experiments.NGFormulaStudy.run
  | _ => throw <| IO.userError "Choose NGSurvey, NGAdmit, NGValid, NGReject, NGLabel, NGCenter, NGMinimum, NGFormula."
