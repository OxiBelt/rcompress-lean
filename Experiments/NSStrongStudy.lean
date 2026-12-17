import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MinimaxAgreement

namespace Experiments.NSStrongStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "unit,profiles,queries,solved,refused,events,writeTotal"
  for d in [1,2,3,4,7] do
    if pos : 0 < d then
      let mut profiles := 0
      let mut yes := 0
      let mut events := 0
      let mut fee := 0
      for h in [d-1,d,d+1,2*d,3*d] do
        for b in [2*d-1,2*d,3*d,4*d] do
          for r in [d,2*d,3*d,4*d] do
            let p := ratio h b r d pos
            profiles := profiles+1
            for v in [0:8] do
              let x := Regret.solve p v
              unless x == exhaustive p v do throw <| IO.userError "oracle"
              if let some path := x then
                unless top path == v && accepts p path do throw <| IO.userError "invalid"
                yes := yes+1
                events := events+path.length
                fee := fee+path.sum
      IO.println s!"{d},{profiles},{profiles*8},{yes},{profiles*8-yes},{events},{fee}"

end Experiments.NSStrongStudy
