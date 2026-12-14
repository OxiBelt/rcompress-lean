import RCompress.Cost.NarrowBill

open RCompress PrefixCode Threshold Slice

namespace ZNarrowStudy

def survey (B w count : Nat) : IO Unit := do
  let raw := direct B w 8
  let t := Packed.table raw
  let expected := Slice.lookup raw B
  let f := Packed.lookup t B
  let mut fields := 0
  let mut bits := 0
  let mut visits := 0
  let mut width := 0
  let mut largest := 0
  for j in [:8] do
    for i in [:raw[j]!.size] do
      let x := i+2
      let band := raw[j]![i]!
      let some line := t[j]? | throw <| IO.userError "row"
      let some segment := line[i]? | throw <| IO.userError "band"
      let d := segment.stride
      fields := fields+band.size
      bits := bits+d*band.size
      width := max width d
      let mut high := 0
      for q in [:band.size] do
        let b := lo B j x + q
        let value := expected j b x
        high := max high value
        let n := Wire.IndexBits.needed (d*q) d
        visits := visits+n
        largest := max largest n
        unless n ≤ 6 && f j b x == value do throw <| IO.userError "packed cell"
      unless d == Wire.Narrow.space high && segment.bytes.size == (d*band.size+7)/8 do
        throw <| IO.userError "nonminimal width"
  for z in [:1008] do
    let k := if z < 4 then z else if z < 8 then count-1-(z-4) else (z-7)*count/1001
    let path := Slice.extract f 0 1 B k 10
    unless path == Slice.extract expected 0 1 B k 10 && save f 0 B path == k do
      throw <| IO.userError "roundtrip"
  let total := Packed.payload t
  let saved := if w = 36 then 2 else 3
  IO.println s!"{B},{fields},{bits},{Packed.bytes t},{Packed.entries t},{total},{Packed.crossings t saved},{width},{largest},{visits}"

end ZNarrowStudy

def main : IO Unit := do
  IO.println "budget,fields,bits,payload_bytes,bands,with_directory,crossover,max_width,max_read,bytes_read"
  ZNarrowStudy.survey 254 36 Enumerate.classes
  ZNarrowStudy.survey 127 32 3105072736
