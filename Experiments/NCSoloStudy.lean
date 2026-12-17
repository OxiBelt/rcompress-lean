import RCompress.Formats.Zlib.Preset.ConsensusHit

namespace Experiments.NCSoloStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "cinfo,common,queries,fast,positive,absent,ambiguous,outsideUnique"
  for i in [0,4,7] do
    let flags := 32 + (31-(256*(16*i+8)+32)%31)%31
    let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*i+8),UInt8.ofNat flags] |
      throw <| IO.userError "header"
    for n in [0,1,2,15,16,255,256,4095,4096,32768] do
      let t := List.replicate n (99:UInt8)
      let d := Preset.a t
      let e := Preset.z t
      let ds := [d,e,d]
      let some p := Catalogue.prepared (Catalogue.frozen ds) | throw <| IO.userError "setup"
      let raw := Preset.probe (min n (h.window-1))
      let copy := periodic d (min (n+1) h.window) 3
      let bodies := [[],[0,1],Preset.vacant++Wire.big 4 1,raw ++ Wire.big 4 (Adler.digest copy),
        raw ++ [0,0,0,0],Deflate.store [7,8,9] ++ Wire.big 4 (Adler.digest [7,8,9])]
      let mut fast := 0
      let mut positive := 0
      let mut absent := 0
      let mut many := 0
      let mut outside := 0
      for body in bodies do
        for k in [0,2,3] do
          let q := request h k body
          let ref := Catalogue.evaluate h k body p.members
          if q.demand ≤ p.code then
            fast := fast+1
            unless ref == Answer.absent.add (Catalogue.cached h.window k body p.representative) do
              throw <| IO.userError "wrong summary"
            if ref == .absent then absent := absent+1 else positive := positive+1
          else
            match ref with
            | .ambiguous => many := many+1
            | .single _ => outside := outside+1
            | .absent => pure ()
      IO.println s!"{i},{n},{bodies.length*3},{fast},{positive},{absent},{many},{outside}"

end Experiments.NCSoloStudy
