import Experiments.NHSourceStudy
import Experiments.NHScopeStudy
import Experiments.NHIdentityStudy
import Experiments.NHSetupStudy
import Experiments.NHCompileStudy
import Experiments.NHResolveStudy
import Experiments.NHPolicyStudy
import Experiments.NHDefaultStudy
import Experiments.NHOrderStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NHSource"] => Experiments.NHSourceStudy.run
  | ["NHScope"] => Experiments.NHScopeStudy.run
  | ["NHIdentity"] => Experiments.NHIdentityStudy.run
  | ["NHSetup"] => Experiments.NHSetupStudy.run
  | ["NHCompile"] => Experiments.NHCompileStudy.run
  | ["NHResolve"] => Experiments.NHResolveStudy.run
  | ["NHPolicy"] => Experiments.NHPolicyStudy.run
  | ["NHDefault"] => Experiments.NHDefaultStudy.run
  | ["NHOrder"] => Experiments.NHOrderStudy.run
  | _ => throw <| IO.userError "Choose NHSource, NHScope, NHIdentity, NHSetup, NHCompile, NHResolve, NHPolicy, NHDefault, NHOrder."
