import RCompress.Formats.Container.PlacedSpelling

open RCompress RCompress.Container Placement Joint Joint.Spelling

namespace MFormStudy

def test (std : Brotli.Standard) (c : Convention) (i len : Nat) (report : Bool) : IO Unit := do
  let p : Profile := ⟨c,false⟩
  let policy : Policy := {profile := p}
  let payload := List.replicate len (42 : UInt8)
  let ps := [Store.piece payload,Store.piece [],Store.piece []]
  let s := Batch.gap ps i
  let mut good := 0
  let mut missed := 0
  let mut falseSize := 0
  let mut maxBytes := 0
  for w in [1:10] do
    for u in [1:10] do
      let a := Samples.make s w u report
      let xs := a.bytes s p
      let flag := !report || u > 1 || xs.length < 128
      let structural := inspect p xs
      let full := (unpack policy std 37 xs)
      let yes := structural == some (a.record s p)
      unless yes == flag && full.isSome == flag &&
          (a.ready s p).length == s.pos+a.prefixBytes.length do
        throw <| IO.userError "admission"
      if yes then
        good := good+1
        unless full == some [payload,[],[]] do throw <| IO.userError "round trip"
      if (inspect p ((Samples.stale s a).bytes s p)).isSome then
        unless i == 0 && yes do throw <| IO.userError "stale"
        missed := missed+1
      if !flag then falseSize := falseSize+1
      maxBytes := max maxBytes xs.length
  IO.println s!"{c == .ordering},{i},{len},{report},81,{good},{missed},{falseSize},{maxBytes}"

end MFormStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,query,payload,report_size,variants,accepted,unshifted_survive,size_refusals,max_bytes"
  for c in [Convention.main,.ordering] do
    for i in [:4] do
      for len in [0,37] do
        for report in [true,false] do MFormStudy.test s c i len report
