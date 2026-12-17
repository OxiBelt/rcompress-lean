import RCompress.Formats.Brotli.Snapshots.Pages.FrequencyFailure

namespace Experiments.MLBadStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

open RCompress.Brotli.Snapshots.Page.Failure

def run : IO Unit := do
  IO.println "shape,width,order,frequency,labels,free,pageData,withHeaders,table"
  let menus : List (List UInt64) := [base,earlier,later,base.reverse,earlier.reverse,later.reverse]
  for p in [4,8,16,32,64,128] do
    for (vs,shape) in [spread p,cluster p].zipIdx do
      let freq := Page.rearrange vs vs.eraseDups .frequent
      unless freq == base do throw <| IO.userError "ordering"
      for (book,j) in menus.zipIdx do
        let xs := Palette.ranks book vs
        let some a := Page.compile p book vs | throw <| IO.userError "assembly"
        for (v,i) in vs.zipIdx do
          unless a.get i == some v do throw <| IO.userError "lookup"
        let free := constantItems p book vs
        let size := a.labels.records.data.size
        IO.println s!"{shape},{p},{j},{book == freq},{Page.charge xs},{free},{size},{a.labels.bytes},{a.masks.bytes.size}"

end Experiments.MLBadStudy
