import RCompress.Formats.Brotli.Snapshots.MaskSerialization

namespace Experiments.MJStoreStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  IO.println "length,width,sourceCases,fields,valid,invalid,wrongLengths"
  for n in [:32] do
    let width := widthOf n
    let count := Snapshots.total n
    let mut ok := 0
    let todo := if width ≤ 14 then 2^width else 0
    let keys := List.range todo ++ [0,count-1,count,2^width-1]
    let mut badLength := 0
    for k in keys do
      let field := Wire.low width k
      let got := readField n field
      unless got.isSome == (Wire.value field < count) do throw <| IO.userError "domain"
      if got.isSome then ok := ok+1
      for wrong in [field.drop 1,false::field] do
        if wrong.length == width then continue
        unless (readField n wrong).isNone do throw <| IO.userError "extent"
        badLength := badLength+1
    for seed in [:128] do
      let xs := (List.range n).map fun i => UInt8.ofNat (seed*17+i*(23*i+231))
      let f := encodeField xs
      unless f.length == width && readField n f == some (Snapshots.observe (0,0) xs) do
        throw <| IO.userError "replay"
    IO.println s!"{n},{width},128,{keys.length},{ok},{keys.length-ok},{badLength}"

end Experiments.MJStoreStudy
