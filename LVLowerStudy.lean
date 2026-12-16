import RCompress.Formats.Brotli.Reference.ExactFileSizes
import RCompress.Formats.Brotli.Reference.ContextFloor

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

open Boundary.Example

def main : IO Unit := do
  IO.println "exclusive,mapped,field,size,floor,slack"
  for cut in [false,true] do
    for active in [false,true] do
      let src := Example.data cut
      let map := src.tables.map
      let on := if active then some (List.replicate 64 (0 : UInt8)) else none
      let f : Shared.File := ⟨src.lz,src.tables.words,src.tables.recipes,map.pairs,on⟩
      let floor := (if cut then exclusiveSize else firstSize) + surcharge f.tables.map
      for k in [4,5,9] do
        let original := Wire.Varint.put 2097241
        let field := if k == 4 then original else
          original.take 3 ++ [original[3]! + 128] ++ List.replicate (k-5) 128 ++ [0]
        let raw := f.writeWith field
        unless (Shared.File.read false raw).isSome && raw.length == floor+k-4 do
          throw <| IO.userError "floor"
        IO.println s!"{cut},{active},{k},{raw.length},{floor},{raw.length-floor}"
