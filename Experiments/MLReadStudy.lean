import RCompress.Formats.Brotli.Snapshots.Pages.ScaledReader

namespace Experiments.MLReadStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "units,size,widthSum,indexBytes,originalHeaders,fields,queries"
  for u in [1,2,3,4,8,24,32] do
    let p := 8*u
    for n in [0,1,p-1,p,p+1,4*p-1,7*p+1,2048,32768] do
      let xs := (List.range n).map fun i =>
        if (i/p)%5 == 0 then 0 else if (i/p)%3 == 0 then i%256 else i%16
      let a := Ends.build u xs
      let some b := Page.store p xs | throw <| IO.userError "standard"
      let ref := xs.toArray
      let mut cases := 0
      for i in [:n+2] do
        if n > 2048 && i%41 != 0 && i+3 < n then continue
        unless a.get i == ref[i]? && b.get i == ref[i]? do throw <| IO.userError "address"
        cases := cases+1
      unless a.data == b.records.data do throw <| IO.userError "changed labels"
      IO.println s!"{u},{n},{(Ends.widths p xs).sum},{a.index.bytes.size},{b.records.directory.size},{a.data.size},{cases}"

end Experiments.MLReadStudy
