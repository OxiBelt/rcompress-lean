import RCompress.Formats.Brotli.Reference.CompiledSlots

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  IO.println "cut,transform,positions,len3,len4,desired,firstId"
  for flag in [false,true] do
    let d := dict flag
    for r in [:255] do
      let mut short := 0
      let mut found := 0
      let mut first := 0
      let indices := if r == 254 then List.range 32768 else [0,1,1024,16383,32766,32767]
      for j in indices do
        let m := r*32768+j
        let some out := d.get 4 m | throw <| IO.userError "missing"
        if out.length == 3 then short := short+1
        if out == wanted then
          found := found+1
          first := m
        unless (out == wanted) == (flag && m == fullCapacity-1) do
          throw <| IO.userError "alias"
      IO.println s!"{flag},{r},{indices.length},{short},{indices.length-short},{found},{first}"
