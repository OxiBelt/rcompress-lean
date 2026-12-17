import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.Pages.GroupedRow

namespace Experiments.MLMapStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,order,period,groups,globalBytes,directory,ordinals,table,combined"
  for n in [4:25] do
    let ws := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .compact ws
    let base := vs.eraseDups
    let freq := base.mergeSort fun a b => vs.count a ≥ vs.count b
    let bank := Wire.Narrow.compress (base.map UInt64.toNat)
    let full := (Wire.Narrow.compress (Palette.ranks base vs)).bytes.size+bank.bytes.size
    for (book,j) in [base,base.reverse,freq].zipIdx do
      for step in [8,16,32,64,128,256,512,1024] do
        let some a := Page.compile step book vs | throw <| IO.userError "layout"
        unless a.bytes == Page.bytesFor step book vs && (a.get vs.length).isNone do
          throw <| IO.userError "extent"
        for (v,i) in vs.zipIdx do
          unless a.get i == some v do throw <| IO.userError "recovery"
        let idx := a.labels.records
        IO.println s!"{n},{vs.length},{j},{step},{Page.amount step vs.length},{full},{idx.directory.size},{idx.data.size},{a.masks.bytes.size},{a.bytes}"

end Experiments.MLMapStudy
