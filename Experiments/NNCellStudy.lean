import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.OptimalEntry

namespace Experiments.NNCellStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "held,peak,writes,lastPossible,minimumCost,previous,potential"
  for h in [1:5] do
    for a in [1:6] do
      for r in [1:8] do
        let p := fixed h a r
        let mut t := seed
        for i in [1:12] do
          let some xs := oracle p i | break
          let c := entry xs
          unless c.parent < i && c.spent == (row t c.parent).spent+i &&
              (row t (i-1)).spent+1 ≤ c.spent do throw <| IO.userError "malformed prefix"
          t := t.push c
        let last := t.size-1
        let q := row t last
        IO.println s!"{h},{a},{r},{last},{q.spent},{q.parent},{q.spent-last}"

end Experiments.NNCellStudy
