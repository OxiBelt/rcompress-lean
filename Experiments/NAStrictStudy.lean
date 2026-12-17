import RCompress.Formats.Zlib.Preset.AmbiguousStream

namespace Experiments.NAStrictStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "common,short,long,identifier,window,firstRaw,firstTotal,same"
  for len in [0,1,15,16,255,256,257,511,512,1024,2048,4095,4096,8192,16384,32767,32768] do
    let x := (List.range len).map fun i => UInt8.ofNat (31*i)
    let y := Preset.longer x
    let p := Preset.compare x y
    unless p.sameId && p.equalSlots == len && y.length == x.length + Adler.modulus do
      throw <| IO.userError "missing position"
    for i in [:8] do
      let w := 2^(8+i)
      let might := p.first w 3
      unless might.isNone == decide (w ≤ len) do throw <| IO.userError "cut"
      IO.println s!"{len},{x.length},{y.length},{Adler.digest y},{w},{might.getD 0},{(might.map (·+10)).getD 0},{might.isNone}"

end Experiments.NAStrictStudy
