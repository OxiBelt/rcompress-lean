import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.StoredPair

namespace Experiments.MJFullStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "kind,length,entries,universal,stride,bytes,reads,largest"
  for n in [:32] do
    for kind in [:2] do
      let size := if kind == 0 then population w.depths n else 256
      let xs := (List.range size).map fun i =>
        if kind == 0 then w.fetch n i else
          (List.range n).map fun j => UInt8.ofNat (i*139+j*j*31+i*j)
      let p := Ordinal.pack xs
      let mut reads := 0
      let mut high := 0
      let width := p.fields.stride
      for (word,i) in xs.zipIdx do
        let need := Wire.IndexBits.needed (i*width) width
        unless p.load i word.length == some (Snapshots.observe (0,0) word) && need ≤ 6 do
          throw <| IO.userError "packed"
        reads := reads+need
        high := max high need
      unless p.count == size && (p.load size n).isNone && width ≤ widthOf n &&
          p.fields.bytes.size == (size*width+7)/8 do throw <| IO.userError "span"
      IO.println s!"{kind},{n},{size},{widthOf n},{width},{p.fields.bytes.size},{reads},{high}"

end Experiments.MJFullStudy
