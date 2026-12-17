import RCompress.Formats.Brotli.Snapshots.Order.AnchorWitness

namespace Experiments.MPBadStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Witness

def run : IO Unit := do
  IO.println "position,prior,tail,total,directory,payload,bytes,decoded,order,indexBytes,dataBytes"
  for i in [:9] do
    let a := (List.range 8).take i ++ [8] ++ (List.range 8).drop i
    let p := specimen.point a
    let b := Page.Ends.build 2 (rank a row)
    unless b.bytes == specimen.price 2 a && b.bytes == (if i == 2 || i == 3 then 136 else
          (if i == 0 || i == 8 then 137 else if i == 1 then 138 else 139)) do
      throw <| IO.userError s!"physical witness {i} gives {b.bytes}"
    for (v,j) in row.zipIdx do
      unless (b.lookup j).bind (fun x => a[x]?) == some v do throw <| IO.userError "decoded"
    let order := String.intercalate "." (a.map toString)
    let hdr := String.intercalate "." (b.index.bytes.toList.map toString)
    let data := String.intercalate "." (b.data.toList.map toString)
    IO.println s!"{i},{p.prior},{p.last},{p.total},{b.index.bytes.size},{b.data.size},{b.bytes},{row.length},{order},{hdr},{data}"

end Experiments.MPBadStudy
