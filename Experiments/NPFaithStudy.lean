import RCompress.Algorithms.Reservation.ForwardCursor
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.PriceSet

namespace Experiments.NPFaithStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "maximum,held,peak,rate,v,words,priceMarkers,checkedBits,longestGap"
  for v in [0,1,2,15,31,63,64,127,257] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(2,3,3),(3,4,4),(8,10,10)] do
      let p := fixed h b r
      let mut t := root
      let mut bits := Marks.first
      let mut prior := 0
      let mut gap := 0
      let mut count := 0
      for _ in [0:v] do
        let a := scan p t
        if a.index == t.rows.size then break
        let cost := a.cost+t.rows.size
        t := record t a
        bits := mark bits cost
        unless bits.size == cost/64+1 && prior < cost do throw <| IO.userError "footprint"
        gap := max gap (cost-prior)
        prior := cost
        for i in [0:t.rows.size] do
          unless marked bits (fee t.rows i) do throw <| IO.userError "lost mark"
          count := count+1
      let mut next := 0
      for n in [0:prior+64] do
        if marked bits n then
          unless next < t.rows.size && fee t.rows next == n do throw <| IO.userError "extra mark"
          next := next+1
        count := count+1
      unless next == t.rows.size do throw <| IO.userError "omission"
      IO.println s!"{v},{h},{b},{r},{t.rows.size-1},{bits.size},{next},{count},{gap}"

end Experiments.NPFaithStudy
