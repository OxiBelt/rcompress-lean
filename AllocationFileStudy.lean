import Experiments.NJPinnedStudy
import Experiments.NJZeroStudy
import Experiments.NJManifestStudy
import Experiments.NJEffectStudy
import Experiments.NJOutputStudy
import Experiments.NJGlobalStudy
import Experiments.NJExactStudy
import Experiments.NJBundleStudy
import Experiments.NJVerifyStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NJPinned"] => Experiments.NJPinnedStudy.run
  | ["NJZero"] => Experiments.NJZeroStudy.run
  | ["NJManifest"] => Experiments.NJManifestStudy.run
  | ["NJEffect"] => Experiments.NJEffectStudy.run
  | ["NJOutput"] => Experiments.NJOutputStudy.run
  | ["NJGlobal"] => Experiments.NJGlobalStudy.run
  | ["NJExact"] => Experiments.NJExactStudy.run
  | ["NJBundle"] => Experiments.NJBundleStudy.run
  | ["NJVerify"] => Experiments.NJVerifyStudy.run
  | _ => throw <| IO.userError "Choose NJPinned, NJZero, NJManifest, NJEffect, NJOutput, NJGlobal, NJExact, NJBundle, NJVerify."
