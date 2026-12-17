import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.PackedPalette

namespace Experiments.MKFieldStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,words,distinct,stride,flat,tight,labels,representatives,labelLoads,maskLoads,maxMask"
  for n in [4:25] do
    let words := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .flat words
    let some b := Online.build 16 vs | throw <| IO.userError "support"
    let p := Palette.tighten b
    let f := Palette.flat b
    let width := p.entries.stride
    let mut reads := 0
    let mut masks := 0
    let mut peak := 0
    for (x,i) in vs.zipIdx do
      let some k := p.dir.index i | throw <| IO.userError "index"
      unless p.load i == some x && p.load i == f.load i do throw <| IO.userError "readback"
      reads := reads+Wire.IndexBits.needed (p.dir.indices.stride*i) p.dir.indices.stride
      let span := Wire.IndexBits.needed (width*k) width
      masks := masks+span
      peak := max peak span
    unless p.bytes ≤ f.bytes && width ≤ 2*n && (p.load vs.length).isNone do
      throw <| IO.userError "payload"
    IO.println s!"{n},{vs.length},{b.table.size},{width},{f.bytes},{p.bytes},{p.dir.indices.bytes.size},{p.entries.bytes.size},{reads},{masks},{peak}"

end Experiments.MKFieldStudy
