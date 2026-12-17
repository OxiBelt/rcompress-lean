import RCompress.Algorithms.Reservation.MarkedHistory
import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.WideReconstruction

namespace Experiments.NRTraceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "v,h,p,r,levels,writes,unaligned,wordLoads,populationCounts,extraCounts"
  for v in [0,1,2,3,15,31,32,33,64,127,255,511,32768,131072] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(8,9,6)] do
      if v > 511 && h == 1 then continue
      let p := fixed h b r
      let .ok m := buildPacked p v | throw <| IO.userError "plan"
      let hold := Wide.begin m.bits m.high
      let (xs,endAt) := Wide.walk m.bits ⟨v,m.high,hold⟩ [] v
      let extra := corners xs.reverse
      unless xs == (Marks.replay m).1 && endAt.loads == (m.high+63)/64 &&
          endAt.counts == m.high/64+extra && extra ≤ xs.length do
        throw <| IO.userError "meter"
      IO.println s!"{v},{h},{b},{r},{xs.length},{m.high},{extra},{endAt.loads},{endAt.counts},{endAt.counts-endAt.loads}"

end Experiments.NRTraceStudy
