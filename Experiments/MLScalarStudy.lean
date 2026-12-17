import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.PageSelection
import RCompress.Formats.Brotli.Snapshots.Pages.CombinedEndpoints

namespace Experiments.MLScalarStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,order,period,headers,fields,values,bytes,old"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let base := vs.eraseDups
    for (o,j) in Page.menu.zipIdx do
      let book := Page.rearrange vs base o
      let xs := Palette.ranks book vs
      for u in [0,1,2,4,8,16,32,64,128] do
        let a := Ends.table u book vs
        let old := Page.fee (8*u) xs + a.values.bytes.size
        let hdr := if u == 0 then 0 else Ends.headerBytes u xs
        unless a.bytes == Ends.quote u xs+a.values.bytes.size && a.bytes ≤ old do
          throw <| IO.userError "bytes"
        for (x,i) in vs.zipIdx do
          unless a.lookup i == some x do throw <| IO.userError "access"
        unless (a.lookup vs.length).isNone do throw <| IO.userError "span"
        IO.println s!"{n},{vs.length},{j},{8*u},{hdr},{a.stream.bytes-hdr},{a.values.bytes.size},{a.bytes},{old}"

end Experiments.MLScalarStudy
