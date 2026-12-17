import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.Pages.PermutedBook

namespace Experiments.MLOrderStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,order,unique,frequencyTests,global,masks,bestPage,worstPage"
  for n in [4:25] do
    let ws := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .flat ws
    let original := vs.eraseDups
    let absolute := Page.charge (Palette.ranks original vs)
    let mask := Page.charge (original.map UInt64.toNat)
    for (o,j) in Page.menu.zipIdx do
      let book := rearrange vs original o
      let codes := Palette.ranks book vs
      unless Page.charge codes == absolute && Page.charge (book.map UInt64.toNat) == mask &&
          original.all book.contains && original.length == book.length do
        throw <| IO.userError "invariance"
      let values := [16,32,64,128,256,512].map (fun size => Page.price size codes)
      let scans := if o == .frequent then vs.length*book.length else 0
      IO.println s!"{n},{j},{book.length},{scans},{absolute},{mask},{values.foldl min 65536},{values.foldl max 0}"

end Experiments.MLOrderStudy
