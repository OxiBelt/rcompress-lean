import RCompress.Algorithms.Reservation.WindowPrices

namespace Experiments.NNWindowStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "ceiling,denominator,held,peak,traffic,events,writes,finalParent,probes,uniformEvents,uniformWrites,powersValid,powersEvents,powersWrites"
  for v in [31,32,33,255,256,257,1023,1024,4096,16384,32767,32768,32769,65535,131072] do
    for (d,h,b,r) in [(1,2,3,4),(2,3,5,9),(8,9,17,81),(4,7,11,17),(1,3,4,4),(1,5,7,6)] do
      if pos : 0 < d then
        let p := ratio h b r d pos
        let .ok s := Plan.build p v | throw <| IO.userError "construction"
        let xs := (Plan.events s.rows v).reverse
        let rule := Joint.schedule h b d v
        let base := doubling v
        let baseOK := accepts p base
        unless accepts p xs && accepts p rule && (xs == rule || xs.sum < rule.sum) &&
            (!baseOK || xs == base || xs.sum < base.sum) do throw <| IO.userError "comparison"
        IO.println s!"{v},{d},{h},{b},{r},{xs.length},{xs.sum},{s.cursor},{s.probes},{rule.length},{rule.sum},{baseOK},{base.length},{base.sum}"

end Experiments.NNWindowStudy
