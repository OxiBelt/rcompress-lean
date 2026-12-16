import RCompress.Formats.Brotli.Reference.FinalOperation

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  IO.println "cut,entries,unchanged,altered,bytes,parameters"
  for flag in [false,true] do
    let r := ops flag
    let entries := r.expand
    let mut changed := 0
    for i in [:entries.size] do
      let some t := entries[i]? | throw <| IO.userError "index"
      let out := t.run special
      if out != special then changed := changed+1
      unless out == (if flag && i == 254 then [65,65,65] else special) do
        throw <| IO.userError "transform"
    unless r.put.length == 769 && r.params.isEmpty && entries.size == 255 do
      throw <| IO.userError "size"
    IO.println s!"{flag},{entries.size},{255-changed},{changed},{r.put.length},{r.params.length}"
