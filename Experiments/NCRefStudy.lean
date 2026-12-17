import RCompress.Formats.Zlib.Preset.CandidateScan

namespace Experiments.NCRefStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "sources,request,window,body,credit,lookups,admitted,decision"
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let c : Bytes := [254,0,7]
  let words := [Preset.vacant ++ Wire.big 4 1,Preset.probe 2 ++ Wire.big 4 (Adler.digest a),
    Preset.probe 2 ++ Wire.big 4 (Adler.digest c),[],[3,0,0,0,0,0],Preset.probe 0 ++ Wire.big 4 (Adler.digest [1,1,1])]
  for ds in [[],[a],[c,b],[a,b,c,a]] do
    let resolver := Catalogue.select (Catalogue.frozen ds)
    for i in [Adler.digest a,Adler.digest c,0] do
      for info in [(0:Fin 8),3,7] do
        let h := Opening.Direct.sample info true
        for (body,index) in words.zipIdx do
          for k in [0,2,3] do
            let src := Catalogue.word h i body
            let hit := resolver i
            let result := Catalogue.evaluate h k body hit
            unless result == Catalogue.oracle ds k src do throw <| IO.userError "reference"
            let accepted := (hit.filterMap (Catalogue.cached h.window k body)).length
            let tag := match result with
              | .absent => "none" | .single _ => "one" | .ambiguous => "many"
            IO.println s!"{ds.length},{i},{h.window},{index},{k},{hit.length},{accepted},{tag}"

end Experiments.NCRefStudy
