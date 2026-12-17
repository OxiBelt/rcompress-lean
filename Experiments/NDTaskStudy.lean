import RCompress.Formats.Zlib.Preset.ParsedTask

namespace Experiments.NDTaskStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "kind,length,bytes,parsed,tokens,variants,rejected,accepted"
  for n in [0,1,2,3,9,17,31] do
    let data := (List.range n).map fun i => UInt8.ofNat (i+17)
    let ts := data.map Token.lit
    let body := Wire.big 4 (Adler.digest data)
    let forms := [Deflate.store data,Deflate.serializeFixed ts,Wire.pack (Deflate.denseBlock true ts)]
    for (raw,kind) in forms.zipIdx do
      let src := raw++body
      let some task := Project.parse 8 src | throw <| IO.userError "raw"
      unless task.tokens == ts && task.trailer == body do throw <| IO.userError "trace"
      let words := [[],raw,src,src.dropLast,src++[0],raw++[0,1,2,3]]
      let mut rejected := 0
      let mut accepted := 0
      for bs in words do
        let ref := Project.parse 8 bs
        for width in [1,2,4,5,16,32] do
          unless Project.parse width bs == ref do throw <| IO.userError "refill"
        if ref.isSome then accepted := accepted+1 else rejected := rejected+1
      IO.println s!"{kind},{n},{src.length},true,{task.tokens.length},{words.length},{rejected},{accepted}"

end Experiments.NDTaskStudy
