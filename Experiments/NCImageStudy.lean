import RCompress.Formats.Zlib.Preset.CachedPayload

namespace Experiments.NCImageStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "window,length,stored,variants,positive,negative,original"
  for i in List.finRange 8 do
    let h := Opening.Direct.sample i true
    for n in [0,1,2,3,h.window-1,h.window,h.window+1,32769] do
      let d := (List.range n).map fun j => UInt8.ofNat (17*j+j/5)
      let img := freeze d
      let r := min h.window n
      let x := if r == 0 then [] else periodic d r 3
      let raw := if r == 0 then Preset.vacant else Preset.probe (r-1)
      let body := raw ++ Wire.big 4 (Adler.digest x)
      let trials := [body,body++[0],body.take (body.length-1),raw++[0,0,0,0],raw,[]]
      let mut yes := 0
      let mut no := 0
      for bs in trials do
        for k in [0,2,3] do
          let file := Catalogue.word h img.identifier.toNat bs
          let got := Catalogue.cached h.window k bs img
          unless got == Zlib.decode (some d) k file do throw <| IO.userError "cache"
          if got.isSome then yes := yes+1 else no := no+1
      unless Catalogue.cached h.window 3 body img == some x do throw <| IO.userError "positive"
      IO.println s!"{h.window},{n},{img.recent.length},{trials.length*3},{yes},{no},{r}"

end Experiments.NCImageStudy
