import RCompress.Formats.Zlib.Preset.KeyRestoration

namespace Experiments.NDRecoverStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "dist,length,output,indices,extent,checked,untouched"
  let history := (List.range 512).map fun i => UInt8.ofNat (37*i+13)
  for d in [1,2,3,4,9,16,33,71,255,256,511,512] do
    for len in [3,4,7,16,65,128,258] do
      let ts := [Token.copy d len,Token.lit 70,Token.copy 2 28]
      let some x := Deflate.Live.expand Tape.splitEngine 512 history 512 ts |
        throw <| IO.userError "expansion"
      let t := Project.Task.mk ts (Wire.big 4 (Adler.digest x))
      let ks := Project.key t history
      let need := (Credit.bill ts).seed
      let proxy := Credit.inflate ts ks
      unless ks.length == min d len && need == d && proxy.length == need &&
          Project.restore t 512 512 ks == some x && Project.passes t 512 512 proxy &&
          Project.key t proxy == ks do throw <| IO.userError "projection"
      IO.println s!"{d},{len},{x.length},{ks.length},{need},{proxy.length},{need-ks.length}"

end Experiments.NDRecoverStudy
