import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.PriceRank

namespace Experiments.NPRankStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "ceiling,h,p,r,prices,rankComparisons,localComparisons,upperPrefixReads,intervalReads"
  for v in [0,1,3,7,15,31,63,127,255,511] do
    for (h,b,r) in [(2,3,4),(3,4,4),(4,5,4),(7,9,8),(1,2,v+1)] do
      if h == 1 && v > 127 then continue
      let p := fixed h b r
      let .ok s := Plan.build p v | throw <| IO.userError "plan"
      let .ok m := buildPacked p v | throw <| IO.userError "packing"
      let mut high := 0
      let mut localCount := 0
      for i in [0:v+1] do
        let cost := fee s.rows i
        let parent := (row s.rows i).parent
        let delta := hits m.bits (cost-i) i
        unless Marks.rank m.bits cost == i && Marks.rank m.bits (cost-i) == parent &&
            i-delta == parent do throw <| IO.userError "decode"
        high := high+cost+(cost-i)
        localCount := localCount+i
      IO.println s!"{v},{h},{b},{r},{m.high+1},{2*(v+1)},{v+1},{high},{localCount}"

end Experiments.NPRankStudy
