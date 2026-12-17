import RCompress.Formats.Container.Roundtrip
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.ConvertedCost

namespace Experiments.NKCapStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "convention,bytes,trials,success,tooSmall,capAndCredit"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  for c in [Convention.main,.ordering] do
    let name := if c == .main then "main" else "ordering"
    let p := Policy.mk ⟨c,false⟩ none (fun _ => none) false false
    for n in [0,1,2,3,8,15,31,64] do
      let xs := List.replicate n (17 : UInt8)
      let file := Builder.emit p.profile [Store.piece xs,.padding 3,Store.piece xs]
      let some f := Frame.parse file | throw <| IO.userError "fixture"
      let peak := Container.Stream.Extraction.peak f.chunks
      let mut ok := 0
      let mut bad := 0
      let mut both := 0
      for k in [0,2*n-1,2*n,2*n+1] do
        for cap in [0,peak-1,peak,peak+1] do
          for i in [0,1,4,5,6,file.length] do
            let input := [file.take i,[],file.drop i]
            let after := (Profiles.convert file).map (fun b => [b])
            let a := Container.Stream.Extraction.decode p std k cap input
            let b := Container.Stream.Extraction.decode (switched p) std k cap after
            unless a == b && a.isSome == decide (2*n ≤ k ∧ peak ≤ cap) do
              throw <| IO.userError "charge"
            if a.isSome then ok := ok+1 else bad := bad+1
            if k < 2*n && cap < peak then both := both+1
      IO.println s!"{name},{n},{ok+bad},{ok},{bad},{both}"

end Experiments.NKCapStudy
