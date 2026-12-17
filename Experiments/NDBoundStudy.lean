import RCompress.Formats.Zlib.Preset.KeyBound

namespace Experiments.NDBoundStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "window,tokens,credit,output,touched,seed,attained"
  for info in [:8] do
    let w := 2^(8+info)
    let d := (List.range w).map fun i => UInt8.ofNat (i*113+71)
    for count in [1,w/128,w/64,w/32] do
      let ts := List.replicate count (Token.copy w 64)
      let k := 64*count
      let some x := Deflate.Live.expand Tape.splitEngine w d k ts | throw <| IO.userError "raw"
      let t := Project.Task.mk ts (Wire.big 4 (Adler.digest x))
      let data := Project.key t d
      unless x.length == k && data.length == min w k &&
          Project.restore t w k data == some x do throw <| IO.userError "sharp"
      IO.println s!"{w},{count},{k},{x.length},{data.length},{(Credit.bill ts).seed},{data.length == min w k}"

end Experiments.NDBoundStudy
