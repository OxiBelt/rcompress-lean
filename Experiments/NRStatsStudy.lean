import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ReplayFrontier

namespace Experiments.NRStatsStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "v,h,p,r,bits,loads,counts,setup,readCost,bitCost,cap,profitable,losing,tied"
  for v in [1,2,3,7,15,31,32,63,64,127,255,1024,32768,131072] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(5,7,6),(8,9,7)] do
      if h == 1 && v > 1024 then continue
      let .ok m := buildPacked (fixed h b r) v | throw <| IO.userError "packed"
      let z := (Wide.restore m).2
      for (setup,readCost,bitCost) in [(0,1,1),(2,1,1),(8,4,1),(20,3,2)] do
        let base := bitCost*m.high
        let overhead := setup+readCost*z.loads
        let cutoff := Wide.threshold base overhead z.counts
        let mut wins := 0
        let mut ties := 0
        for pop in [0:130] do
          let charge := overhead + pop*z.counts
          unless (cutoff.any fun q => pop ≤ q) == decide (charge < base) do
            throw <| IO.userError "crossover"
          if charge == base then ties := ties+1
          if charge < base then wins := wins+1
        let shown := match cutoff with | none => "none" | some x => toString x
        IO.println s!"{v},{h},{b},{r},{m.high},{z.loads},{z.counts},{setup},{readCost},{bitCost},{shown},{wins},{130-wins-ties},{ties}"

end Experiments.NRStatsStudy
