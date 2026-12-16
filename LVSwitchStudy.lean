import RCompress.Formats.Brotli.Reference.ChangedPriority

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

open Boundary.Example

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := mapped true
  let src := f.compile s
  IO.println "context,frontLength,distance,payload,otherStreamRejected"
  for ctx in [:64] do
    let got := probe src ctx
    let ans := if ctx == 0 then special else wanted
    unless got == some ans do throw <| IO.userError "selection"
    if ctx < 2 then
      let g := trim f ctx
      let id := if ctx == 0 then finalID else frontID
      let stream := encode g 4 id 3
      let other := if ctx == 0 then ordinaryWire else late true
      let raw := g.put
      let good := Shared.decompress s true raw 3 stream
      let bad := Shared.decompress s true raw 3 other
      unless good == some wanted && bad.isNone do throw <| IO.userError "cross"
      IO.println s!"{ctx},{ans.length},{address g id},{stream.length},{bad.isNone}"
