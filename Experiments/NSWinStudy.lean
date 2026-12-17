import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MinimaxWindows

namespace Experiments.NSWinStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "ceiling,d,h,p,r,queriesBound,allProbes,probeLimit,regret,writes,events,ordinaryRegret,ordinaryWrites,ordinaryEvents"
  for v in [0,1,2,7,8,15,31,63,127,255,256,511,1024,4096,16384,32768] do
    for (d,h,b,r) in [(1,2,3,4),(2,3,5,9),(8,9,17,81),(1,3,4,4),(1,5,6,4),(1,8,10,10)] do
      if pos : 0 < d then
        let p := ratio h b r d pos
        let (some xs,paid) := Regret.bill p v | throw <| IO.userError "optimizer"
        match hit : Plan.build p v with
        | .error _ => throw <| IO.userError "baseline"
        | .ok s =>
          let c := profile hit
          let standard := (Plan.events s.rows v).reverse
          let (amount,fee) := Regret.evaluate c xs
          let (ordinary,loss) := Regret.evaluate c standard
          let bound := (height v+2)*(2*v-1)
          unless paid ≤ bound && fee ≤ loss && ordinary ≤ amount &&
              (fee != loss || xs == standard) do throw <| IO.userError "comparison"
          IO.println s!"{v},{d},{h},{b},{r},{height v+2},{paid},{bound},{fee},{amount},{xs.length},{loss},{ordinary},{standard.length}"

end Experiments.NSWinStudy
