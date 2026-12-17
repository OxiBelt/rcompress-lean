import RCompress.Formats.Zlib.Preset.ExactTask

namespace Experiments.NDWireStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "kind,bytes,supplied,credits,parsed,successes,failures"
  let ds : List Bytes := [[],[1],[1,2],[1,2,1],[2,0,2]]
  let triple : Bytes := [1,2,1]
  let raw := Preset.probe 2
  let base := raw ++ Wire.big 4 (Adler.digest triple)
  let bodies := [base,base.dropLast,base++[0],raw++[0,0,0,0],
    Deflate.store triple++Wire.big 4 (Adler.digest triple),[],Preset.vacant++Wire.big 4 1]
  for (body,i) in bodies.zipIdx do
    let t := Project.parse 8 body
    let mut positive := 0
    let mut negative := 0
    for d in ds do
      for k in [0,2,3,4] do
        let out := Catalogue.run 32768 k d body
        let replay := t.bind fun p => do
          let y ← Deflate.Live.expand Tape.splitEngine 32768 d k p.tokens
          if p.trailer == Wire.big 4 (Adler.digest y) then some y else none
        unless out == replay do throw <| IO.userError "wire"
        if out.isSome then positive := positive+1 else negative := negative+1
    IO.println s!"{i},{body.length},{ds.length},{4},{t.isSome},{positive},{negative}"

end Experiments.NDWireStudy
