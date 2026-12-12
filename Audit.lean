import Lean
import RCompress

/-! Reject hidden proof dependencies, including axioms introduced by native evaluation. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for file in ← (System.FilePath.mk "RCompress").walkDir do
    if file.extension == some "lean" then
      let mod := (file.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains mod do
        throwError "module missing from RCompress imports: {mod}"
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for (name, decl) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless (`RCompress).isPrefixOf mod do continue
    count := count + 1
    if decl.isTheorem then proofs := proofs + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name} from {mod}"
  if proofs == 0 then throwError "no project theorems audited"
  logInfo m!"Audited {count} declarations including {proofs} theorem declarations"
