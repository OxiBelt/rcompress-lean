import RCompress.Formats.Container.Roundtrip
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.PolicySeparation

namespace Experiments.NKPolicyStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "bytes,raw,grant,entries,profiles,accepted,remaining"
  let some std := Brotli.standard | throw <| IO.userError "built-in tables"
  for n in [0,1,2,8,31,64,128,256] do
    let x := (List.range n).map (fun i => (37*i+8).toUInt8)
    for raw in [false,true] do
      let piece := if raw then Store.piece x else Store.plain (.br n) (Brotli.store x)
      let rows := Builder.rows (Builder.complete [.padding 0,piece,.padding 2])
      for k in ([0,n-1,n,n+1] : List Nat).eraseDups do
        let evalAt := fun cfg => (execute cfg std {} k rows).map fun z =>
          (z.1.exported,z.1.finished,z.2)
        let answer := evalAt {}
        unless answer.isSome == decide (n ≤ k) do throw <| IO.userError "raw gate"
        for c in [Convention.main,.ordering] do
          for pad in [false,true] do
            unless evalAt (under {} ⟨c,pad⟩) == answer do throw <| IO.userError "layout leakage"
        IO.println s!"{n},{raw},{k},{rows.length},4,{answer.isSome},{(answer.map (fun z => z.2.2)).getD 0}"

end Experiments.NKPolicyStudy
