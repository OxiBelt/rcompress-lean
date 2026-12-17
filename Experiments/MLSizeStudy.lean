import RCompress.Formats.Brotli.Snapshots.Pages.RelativeOffset

namespace Experiments.MLSizeStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "units,width,labels,starts,lastStart,nominalEnd,physicalEnd,overhang"
  for u in [1,2,3,4,6,8,16,32] do
    let p := 8*u
    for n in [1,p-1,p,p+1,2*p-1,3*p+1,2048] do
      let xs := (List.range n).map fun i => if (i/p)%3 == 1 then 0 else (i*41+13)%16
      let ws := Ends.widths p xs
      let idx := Narrow.compress (Ends.marks ws)
      let mut bytes := 0
      let mut start := 0
      for (item,i) in (Page.slabs p xs).zipIdx do
        let offset := u*Ends.point idx i
        unless offset == bytes && Ends.point idx (i+1)-Ends.point idx i == item.stride do
          throw <| IO.userError "offset"
        start := offset
        bytes := bytes+item.bytes.size
      let endPos := u*Ends.point idx ws.length
      unless bytes ≤ endPos && (n%p != 0 || endPos == bytes) do throw <| IO.userError "tail"
      IO.println s!"{u},{p},{n},{ws.length},{start},{endPos},{bytes},{endPos-bytes}"

end Experiments.MLSizeStudy
