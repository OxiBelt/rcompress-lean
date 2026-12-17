import RCompress.Algorithms.Reservation.HorizonControls

namespace Experiments.NMControlStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "workload,limit,unit,held,peak,minimumUniformTraffic,events,totalRebuild,peakAtLimit,observedWorst"
  for (kind,w) in [("small",256),("deflate",32768),("http",8388608),("brotli",2^24-16),
      ("largeWindow",2^62-16)] do
    let d := 16
    for a in [17:33] do
      let b := a+d
      let some (plan,rate) := fromRate a b d w | throw <| IO.userError "budget"
      let mut worst := 0
      let mut old := 0
      for y in plan.reverse do
        let bill := atDemand (old+1) plan
        unless bill.held == y && bill.held*d ≤ a*(old+1) && bill.peak*d ≤ b*(old+1) &&
            bill.writes*d ≤ rate*(old+1) do throw <| IO.userError "onset"
        worst := max worst ((bill.writes*d+old)/(old+1))
        old := y
      unless old == w && plan.length ≤ depth a d w do throw <| IO.userError "end"
      IO.println s!"{kind},{w},{d},{a},{b},{rate},{plan.length},{plan.sum},{(atDemand w plan).peak},{worst}"

end Experiments.NMControlStudy
