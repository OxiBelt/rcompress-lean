import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ObservedMasks

namespace Experiments.MKBookStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,words,stamps,independent,largest,unique,plain"
  for n in [4:25] do
    let ws := (List.range (population w.depths n)).map (w.fetch n)
    let codes := Palette.labels .flat ws
    let ref := ws.map Palette.image
    let pairs := ref.eraseDups
    let book := Palette.support codes
    unless codes == Palette.labels .compact ws && codes.map (Palette.unpack n) == ref &&
        book.length == pairs.length && book.map (Palette.unpack n) == pairs do
      throw <| IO.userError "image"
    let histogram := book.map fun x => codes.count x
    let plain := (List.replicate n true,List.replicate n true)
    IO.println s!"{n},{ws.length},{book.length},{pairs.length},{histogram.foldl max 0},{histogram.count 1},{ref.count plain}"

end Experiments.MKBookStudy
