import RCompress.Formats.Brotli.Reference.MinimumAttained

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  let f := Example.data false
  let src := f.compile s
  IO.println "id,address,large,output,encoded,short"
  for id in [32767,fullCapacity-1,32*fullCapacity-1,finalID] do
    let c := Singleton.choose (address f id)
    let word := c.write 4 special.length
    let small := (decode s.context src true 3 word).isSome
    unless decode s.context src true 4 word == some special && !small do
      throw <| IO.userError "hit"
    IO.println s!"{id},{address f id},{c.window.large},{special.length},{word.length},{small}"
