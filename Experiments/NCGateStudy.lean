import RCompress.Formats.Zlib.Preset.MessageEnvelope

namespace Experiments.NCGateStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "sources,header,queries,unknown,preflight,fallback,uniqueAfterFallback,ambiguous"
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let c : Bytes := [1,2,3]
  let options := [[],[a],[a,a],[a,b],[a,c,b,a],[c,b,b]]
  for (ds,idx) in options.zipIdx do
    for info in List.finRange 8 do
      let h := Opening.Direct.sample info true
      let mut missing := 0
      let mut fast := 0
      let mut fallback := 0
      let mut recovered := 0
      let mut conflicts := 0
      for id in [0,Adler.digest a,Adler.digest c] do
        let group := Catalogue.compile ds id
        for body in [[],Preset.vacant ++ Wire.big 4 1, Preset.probe 2 ++ Wire.big 4 (Adler.digest a),
            Preset.probe 0 ++ Wire.big 4 (Adler.digest [1,1,1]), Deflate.store a ++ Wire.big 4 (Adler.digest a)] do
          for k in [0,3] do
            let answer := Catalogue.dispatch h k body group
            unless answer == Catalogue.oracle ds k (Catalogue.word h id body) do
              throw <| IO.userError "dispatch"
            match group with
            | none => missing := missing+1
            | some g =>
              if (request h k body).demand ≤ g.code then fast := fast+1
              else
                fallback := fallback+1
                match answer with
                | .single _ => recovered := recovered+1
                | .ambiguous => conflicts := conflicts+1
                | .absent => pure ()
      IO.println s!"{idx},{info.val},{missing+fast+fallback},{missing},{fast},{fallback},{recovered},{conflicts}"

end Experiments.NCGateStudy
