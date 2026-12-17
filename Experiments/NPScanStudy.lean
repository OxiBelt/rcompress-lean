import RCompress.Algorithms.Reservation.ForwardCursor
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkScan

namespace Experiments.NPScanStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "h,p,r,rows,origins,winners,exhausted,probes,additionalBits"
  for (h,b,r) in [(1,2,12),(2,3,3),(2,3,4),(4,5,4),(7,8,5),(8,10,10)] do
    let p := fixed h b r
    let mut s := root
    let mut bits := Marks.first
    let mut cases := 0
    let mut wins := 0
    let mut probes := 0
    let mut reads := 0
    for n in [1:130] do
      for i in [0:n] do
        let cost := fee s.rows i
        let (ans,charged) := Marks.find p bits n (Marks.last s.rows) i cost 0 cost (n-i)
        let ref := Plan.seek p s.rows i 0 (n-i)
        unless ans == ref && charged == spentThrough s.rows ref.index do
          throw <| IO.userError "simulation"
        if ans.index < n then wins := wins+1
        probes := probes+ans.probes
        reads := reads+charged-cost
        cases := cases+1
      let a := scan p s
      if a.index ≥ n then break
      bits := mark bits (a.cost+n)
      s := record s a
    IO.println s!"{h},{b},{r},{s.rows.size},{cases},{wins},{cases-wins},{probes},{reads}"

end Experiments.NPScanStudy
