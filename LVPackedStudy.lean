import RCompress.Formats.Brotli.Reference.ExactFileSizes

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  IO.println "cut,prefixBytes,varint,tableBytes,total,required,distance,ordinaryLimit"
  for cut in [false,true] do
    let f := Example.data cut
    let word := f.put
    let number := if cut then exclusiveSize else firstSize
    let actual := address f finalID
    unless word.length == number && actual == ordinaryMax+1 &&
        Shared.File.read false word == some f do throw <| IO.userError "reconstruction"
    IO.println s!"{cut},{f.lz.length},{(Wire.Varint.put f.lz.length).length},{f.tables.put.length},{word.length},{number},{actual},{ordinaryMax}"
