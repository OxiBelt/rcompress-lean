import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.CarryIndex

namespace Experiments.NNCarryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "held,peak,writes,limit,firstImpossible,probes,positive,subsequentNegative"
  for h in [0:5] do
    for b in [0:6] do
      for r in [0:5] do
        let p := fixed h b r
        let mut s := root
        for _ in [0:30] do
          match step p s with
          | .ok t => s := t
          | .error e =>
            unless e.probes+1 == 2*e.atSize do throw <| IO.userError "work"
            let checked := decide (e.atSize ≤ 10)
            if checked then
              unless (oracle p (e.atSize-1)).isSome do throw <| IO.userError "previous"
              for v in [e.atSize:12] do
                unless (oracle p v).isNone do throw <| IO.userError "later"
            IO.println s!"{h},{b},{r},30,{e.atSize},{e.probes},{checked},{if checked then 12-e.atSize else 0}"
            break

end Experiments.NNCarryStudy
