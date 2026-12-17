import RCompress.Algorithms.Reservation.ScanAccounting
import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.EarlyRegret

namespace Experiments.NSLossStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,valid,stops,unspentCapacity,clippedExcess,totalRegret,exactStops"
  for v in [1:12] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(4,6,5)] do
      let p := fixed h b r
      let .ok s := Plan.build p v | throw <| IO.userError "reference"
      let all := candidates p v
      let mut waste := 0
      let mut excess := 0
      let mut sum := 0
      let mut exactN := 0
      for xs in all do
        for n in [1:v+1] do
          let bill := atDemand n xs
          let minBill := (Plan.row s.rows n).spent
          let clipped := (clip n xs).sum
          unless minBill ≤ clipped && bill.writes == clipped+(bill.held-n) do
            throw <| IO.userError "charge"
          waste := waste+(bill.held-n)
          excess := excess+(clipped-minBill)
          sum := sum+(bill.writes-minBill)
          if bill.writes == minBill then exactN := exactN+1
      IO.println s!"{v},{h},{b},{r},{all.length},{all.length*v},{waste},{excess},{sum},{exactN}"

end Experiments.NSLossStudy
