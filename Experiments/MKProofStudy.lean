import RCompress.Formats.Brotli.Snapshots.PairLanguage
import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Snapshots.FullFootprint

namespace Experiments.MKProofStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  let words := (language 4 (0,0)).map (witness 4 (0,0))
  unless words.length == 16 do throw <| IO.userError "support"
  IO.println "length,cap,requested,chosen,raw,offered,final,extra"
  for n in [:34] do
    let ws := (List.range n).map fun i => words[i%16]?.getD []
    for cap in [0,1,15,16,32] do
      for (method,j) in Palette.forms.zipIdx do
        let given := Palette.prepare .flat cap method ws
        let actual := Palette.protect .flat cap method ws
        let out := Palette.guarded .flat cap (fun _ => method) 4 ws
        unless out.payload == min given.bytes (8*n) && actual.bytes == out.payload do
          throw <| IO.userError "price"
        if n == 17 && cap == 16 && method == .direct && given.bytes != 137 then
          throw <| IO.userError "edge"
        for (x,i) in ws.zipIdx do
          unless out.load i x.length == some (Palette.image x) do throw <| IO.userError "guard"
        IO.println s!"{n},{cap},{j},{Palette.forms.idxOf actual.form},{8*n},{given.bytes},{out.payload},{given.bytes-8*n}"

end Experiments.MKProofStudy
