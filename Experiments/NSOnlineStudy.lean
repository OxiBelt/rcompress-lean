import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MinimaxPlan

namespace Experiments.NSOnlineStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "ceiling,h,p,r,events,terminalWrites,minimumRegret,measuredWorst,earliestWorst,terminalOptimum"
  for v in [0,1,2,3,4,7,8,15,16,31,32,127,255,256,257,4096,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(4,5,4),(7,8,8)] do
      let p := fixed h b r
      match hit : Plan.build p v with
      | .error _ => throw <| IO.userError "baseline"
      | .ok _ =>
        let c := profile hit
        let answer := locate p c v
        let some xs := Regret.solve p v | throw <| IO.userError "solution"
        let mut g := 0
        let mut earliest := 0
        for n in [1:v+1] do
          let extra := (atDemand n xs).writes-c.amount n
          if g < extra then
            g := extra
            earliest := n
        unless g == answer.gap && accepts p xs && top xs == v do throw <| IO.userError "score"
        IO.println s!"{v},{h},{b},{r},{xs.length},{xs.sum},{answer.gap},{g},{earliest},{c.amount v}"

end Experiments.NSOnlineStudy
