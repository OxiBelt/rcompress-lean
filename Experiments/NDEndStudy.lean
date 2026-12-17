import RCompress.Formats.Zlib.Preset.ProjectedDecode

namespace Experiments.NDEndStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "window,case,bytes,variants,exact,absent,single,ambiguous"
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let ds := [a,b,[0,1],a]
  let db := Catalogue.compile ds
  for info in List.finRange 8 do
    let h := Opening.Direct.sample info true
    let words := [Preset.echo h a,h.bytes++Preset.envelope a Preset.vacant [],
      h.bytes++Preset.envelope a (Preset.probe 0) [1,1,1],Zlib.encode a,
      Zlib.encode [],[],h.bytes++[0,0,0,0]]
    for (src,i) in words.zipIdx do
      let variants := (src.zipIdx.map fun b => src.set b.2 (b.1 ^^^ 1)) ++ [src,src++[0]]
      let mut n := 0
      let mut misses := 0
      let mut good := 0
      let mut many := 0
      for raw in variants do
        for k in [0,2,3] do
          let ref := Catalogue.oracle ds k raw
          unless Project.decode 1 db k raw == ref && Project.decode 8 db k raw == ref &&
              Project.decode 32 db k raw == ref do throw <| IO.userError "complete"
          n := n+1
          match ref with
          | .single _ => good := good+1
          | .absent => misses := misses+1
          | .ambiguous => many := many+1
      IO.println s!"{h.window},{i},{src.length},{variants.length},{n},{misses},{good},{many}"

end Experiments.NDEndStudy
