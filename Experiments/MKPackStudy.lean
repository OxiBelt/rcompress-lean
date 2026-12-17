import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.PackedLabels

namespace Experiments.MKPackStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,unique,bits,bytes,computed,readbacks,missing"
  for n in [4:25] do
    let count := population w.depths n
    let words := (List.range count).map (w.fetch n)
    let vs := Palette.labels .flat words
    let some b := Online.build 16 vs | throw <| IO.userError "bound"
    let d := Palette.directory b
    let limit := Snapshots.bits vs.eraseDups.length
    unless d.indices.stride == limit && d.indices.bytes.size == (count*limit+7)/8 do
      throw <| IO.userError "bytes"
    for i in [:count+2] do
      unless (d.index i).bind (fun k => b.table[k]?) == vs[i]? do
        throw <| IO.userError "read"
    IO.println s!"{n},{count},{b.table.size},{limit},{d.indices.bytes.size},{(count*limit+7)/8},{count},2"

end Experiments.MKPackStudy
