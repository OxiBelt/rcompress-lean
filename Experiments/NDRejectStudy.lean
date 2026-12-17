import RCompress.Formats.Zlib.Preset.GuardedRecovery

namespace Experiments.NDRejectStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "kind,proper,variants,parseRejected,creditRejected,examined,absent,conflict"
  let h := Opening.Direct.sample 0 true
  let src : List Bytes := [[1,2,1],[2,0,2],[3,2,1],[],[1,2,1]]
  let images := Catalogue.frozen src
  let ts := [Token.copy 3 3]
  let tail := Wire.big 4 (Adler.digest [1,2,1])
  let bodies := [Preset.probe 2 ++ tail,
    Wire.pack (Deflate.denseBlock true ts) ++ tail,
    Deflate.store [1,2,1] ++ tail, Preset.probe 256 ++ tail,
    Preset.vacant ++ Wire.big 4 1]
  for (bs,i) in bodies.zipIdx do
    let mut variants := 0
    let mut bad := 0
    let mut low := 0
    let mut absent := 0
    let mut ambiguous := 0
    for n in [:bs.length+2] do
      let x := (bs++[0]).take n
      for k in [0,2,3] do
        let oracle := Catalogue.evaluate h k x images
        unless Project.fallback 8 h k x images == oracle &&
            Project.fallback 17 h k x images == oracle do throw <| IO.userError "fallback"
        variants := variants+1
        if oracle == .absent then absent := absent+1
        if oracle == .ambiguous then ambiguous := ambiguous+1
        match Project.parse 8 x with
        | none => bad := bad+1
        | some t => if !Project.ready t h.window k then low := low+1
    IO.println s!"{i},{bs.length},{variants},{bad},{low},{variants-bad-low},{absent},{ambiguous}"

end Experiments.NDRejectStudy
