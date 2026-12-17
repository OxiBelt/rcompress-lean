import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.Pages.RowMinimum

namespace Experiments.MLFloorStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,limit,oldBytes,newBytes,delta,full"
  for n in [4:25] do
    let ws := Palette.batch w 2048 n
    for k in [0,1,2,4,8,16,256] do
      let ref := Palette.guarded .flat k (fun _ => .compact) n ws
      let idx := Page.builder .flat k Page.pageWidths n ws
      unless idx.payload ≤ ref.payload && idx.payload ≤ 8*ws.length do
        throw <| IO.userError "charge"
      for (xs,i) in ws.zipIdx do
        unless idx.load i n == ref.load i n && idx.load i n == some (Palette.image xs) do throw <| IO.userError "flags"
      IO.println s!"{n},{ws.length},{k},{ref.payload},{idx.payload},{ref.payload-idx.payload},{8*ws.length}"

end Experiments.MLFloorStudy
