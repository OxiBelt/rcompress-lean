import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.PaletteRead

namespace Experiments.MKFixStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,slots,table,stride,bytes,reads,crossing,singleByte,constant"
  for n in [4:25] do
    let words := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .compact words
    let some out := Online.build 16 vs | throw <| IO.userError "support"
    let entry := Palette.flat out
    let b := entry.dir.indices.stride
    let mut crossing := 0
    let mut reads := 0
    let mut single := 0
    for (x,i) in vs.zipIdx do
      let q := Wire.IndexBits.needed (b*i) b
      let high := b == 3 && (i%8 == 2 || i%8 == 5)
      unless entry.load i == some x && q == (if b == 0 then 0 else if high then 2 else 1) do
        throw <| IO.userError "lane"
      reads := reads+q
      if q == 1 then single := single+1
      if q == 2 then crossing := crossing+1
    unless (entry.load vs.length).isNone do throw <| IO.userError "missing"
    IO.println s!"{n},{vs.length},{entry.words.size},{b},{entry.bytes},{reads},{crossing},{single},{vs.length-crossing-single}"

end Experiments.MKFixStudy
