import RCompress.Formats.Brotli.Reference.OneContext

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let reps : List Recipes := [⟨[],[⟨0,0,0⟩],[]⟩,⟨[],[⟨0,0,1⟩],[]⟩]
  IO.println "selected,prefix,probes,accepted,rejected"
  for index in [0,1] do
    for n in [0,1,4,16] do
      let f : Shared.File := ⟨List.replicate n 27,[],reps,[⟨0,0⟩,⟨0,1⟩],
        some ((List.range 64).map fun i => UInt8.ofNat ((i+index)%2))⟩
      let h : History := ⟨#[1,2,3,4],{}⟩
      let e : Environment := ⟨s.context,f.compile s,1024,true⟩
      let mut ok := 0
      let mut all := 0
      for ctx in [:64] do
        let e' := {e with sources := (trim f ctx).compile s}
        for d in [0,1,4,5,4+n,5+n,21+n,48+n,111+n,1024+n] do
          for k in [0,23,24] do
            let r : Reference := ⟨0,d,24,ctx⟩
            let res := copy e h r k
            unless res == copy e' h r k do throw <| IO.userError "copy"
            all := all+1
            if res.isSome then ok := ok+1
      IO.println s!"{index},{n},{all},{ok},{all-ok}"
