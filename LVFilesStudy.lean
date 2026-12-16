import RCompress.Formats.Brotli.Reference.ThresholdTables

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  IO.println "terminal,words,recipes,bindings,perList,capacity,lastOutput"
  for b in [false,true] do
    let t := tables b
    let ds := t.dictionaries s
    let some out := lookup 4 ds (64*fullCapacity-1) | throw <| IO.userError "last"
    unless ds.length == 64 && ds.all (fun d => d.capacity 4 == fullCapacity) &&
        out == (if b then [65,65,65] else special) do throw <| IO.userError "order"
    IO.println s!"{b},{t.words.length},{t.recipes.length},{ds.length},{fullCapacity},{Routing.mass 4 ds},{out.length}"
