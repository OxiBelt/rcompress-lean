import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointSelection

namespace Experiments.MLTradeStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,cap,words,units,order,payload,old,save,attempts"
  for n in [4:25] do
    for k in [0,1,8,32,128,512,1024,2048] do
      let vs := Palette.labels .flat (Palette.batch w k n)
      let base := vs.eraseDups
      let current := Ends.outcome vs base Ends.units
      let wr := Ends.winner vs base Ends.units
      let some ref := Page.selected vs base Page.pageWidths | throw <| IO.userError "prior"
      let mut best := ref.bytes
      for o in Page.menu do
        let book := rearrange vs base o
        for u in 0::Ends.units do
          best := min best (Ends.table u book vs).bytes
      unless best == current.bytes && current.bytes ≤ ref.bytes do throw <| IO.userError "best"
      for (v,i) in vs.zipIdx do
        unless current.lookup i == some v do throw <| IO.userError "recover"
      IO.println s!"{n},{k},{vs.length},{wr.size},{Page.menu.idxOf wr.order},{current.bytes},{ref.bytes},{ref.bytes-current.bytes},27"

end Experiments.MLTradeStudy
