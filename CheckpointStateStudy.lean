import Experiments.NFWordStudy
import Experiments.NFOptimalStudy
import Experiments.NFObservationStudy
import Experiments.NFSurveyStudy
import Experiments.NFAdmitStudy
import Experiments.NFResumeStudy
import Experiments.NFGroupsStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NFWord"] => Experiments.NFWordStudy.run
  | ["NFOptimal"] => Experiments.NFOptimalStudy.run
  | ["NFObservation"] => Experiments.NFObservationStudy.run
  | ["NFSurvey"] => Experiments.NFSurveyStudy.run
  | ["NFAdmit"] => Experiments.NFAdmitStudy.run
  | ["NFResume"] => Experiments.NFResumeStudy.run
  | ["NFGroups"] => Experiments.NFGroupsStudy.run
  | _ => throw <| IO.userError "Choose NFWord, NFOptimal, NFObservation, NFSurvey, NFAdmit, NFResume, NFGroups."
