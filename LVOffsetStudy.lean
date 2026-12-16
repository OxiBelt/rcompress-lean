import RCompress.Formats.Brotli.Reference.LastAddress

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  IO.println "cut,bindings,id,address,extended,wire,output"
  for flag in [false,true] do
    let pre := 2097241
    let d := dict false
    let t := dict flag
    for n in [1:65] do
      let ds := List.replicate (n-1) d ++ [t]
      let id := n*fullCapacity-1
      let distance := pre+1+id
      let some out := lookup 4 ds id | throw <| IO.userError "index"
      let c := Singleton.choose distance
      unless out == outcome flag && c.window.large == (n == 64) do
        throw <| IO.userError "last"
      IO.println s!"{flag},{n},{id},{distance},{c.window.large},{(c.write 4 out.length).length},{out.length}"
