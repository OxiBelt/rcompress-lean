import RCompress.Formats.Zstd.Huffman.Pairs.FourMarkers

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "regenerated,lane,items,marker_index,accepted,expected"
  for n in List.range' 6 16 do
    let raw := parallelWire 48 (List.replicate n 53)
    for column in [:4] do
      let i := if column == 3 then raw.length-1 else 5+(column+1)*width n
      let count := if column == 3 then lastCount n else chunk n
      let mut accepted := 0
      for x in [:256] do
        let t := UInt8.ofNat x
        let r := decodeFour 48 n (raw.set i t)
        unless r.isSome == flag count t do throw <| IO.userError "mark"
        if r.isSome then accepted := accepted+1
      IO.println s!"{n},{column},{count},{i},{accepted},{if count%2 == 0 then 1 else 16}"
