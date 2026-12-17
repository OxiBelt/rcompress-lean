import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.Pages.ConstantRow

namespace Experiments.MLWordStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,page,first,count,frequent,zero,bestZero,bytes"
  for n in [4:25] do
    let ws := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .compact ws
    let book := vs.eraseDups
    let freq := (book.map vs.count).foldl max 0
    for p in [8,16,32,64,128] do
      let mut rows := #[]
      let mut best := 0
      for (x,which) in book.zipIdx do
        let ordered := x::book.erase x
        let ranks := Palette.ranks ordered vs
        let some a := Page.store p ranks | throw <| IO.userError "layout"
        let mut free := 0
        for (k,i) in ranks.zipIdx do
          unless a.early i == some k && a.early i == a.get i do throw <| IO.userError "access"
          if a.localWidth i == 0 then free := free+1
        unless (a.early ranks.length).isNone do throw <| IO.userError "extent"
        best := max best free
        rows := rows.push (which,vs.count x,free,a.bytes)
      for (j,count,free,bytes) in rows do
        IO.println s!"{n},{p},{j},{count},{count == freq},{free},{best},{bytes}"

end Experiments.MLWordStudy
