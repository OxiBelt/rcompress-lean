import RCompress.Formats.Shared.Search.AttainSearch

namespace Experiments.LXLowerStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let raw := Saturated.file.put
  let some parsed := Shared.File.read false raw | throw <| IO.userError "file"
  let some [d] := (parsed.compile s).order 0 | throw <| IO.userError "order"
  let tables := bases.map (buildAt fewer d)
  IO.println "target,dictionary,words,fields,possibleIDs,queries,found,chosen"
  let mut inputs := [([0,1,2,3] : Bytes),[255,254,253,252]]
  for r in [0,1,127,128,254] do
    let some out := d.get 4 (1024*r+77) | throw <| IO.userError "word"
    inputs := inputs ++ [out]
  for (target,i) in inputs.zipIdx do
    let probes := (tables.map fun t => costAt t target).sum
    let first := askAt (tables.headD []) target
    let count := (tables.filter fun t => (askAt t target).isSome).length
    unless probes == 255 && first == direct d 4 target &&
        count == (if first.isSome then 1 else 0) do throw <| IO.userError "sharp"
    IO.println s!"{i},{raw.length},1024,255,{d.capacity 4},{probes},{count},{first.map toString |>.getD "-"}"

end Experiments.LXLowerStudy
