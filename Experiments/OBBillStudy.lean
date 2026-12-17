import RCompress.Algorithms.Reservation.MaterializedCost

namespace Experiments.OBBillStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "horizon,strategy,chunks,growth,stable,slots,writes,held,peak,bulkExcess"
  for w in [2,7,31,1008,2032,65520,2^24-16] do
    for pol in [Strategy.terminal,.minimax,.powers] do
      let q : Settings := ⟨pol,65536⟩
      let mut b : Bank := {}
      let mut c := Buffer.init (q.plan w)
      let mut growth := 0
      let mut events := 0
      let mut slots := 0
      let mut puts := 0
      let mut peak := 0
      let mut excess := 0
      for n in [1,2,3,7,29,1,0,2,127,33,521,919,3072,9000] do
        let a := b.add (List.replicate n 88)
        let result := Growth.flush c a
        let old := b.tape.base.cells.size
        let fresh := result.2.tape.base.cells.size
        let delta := measured old fresh n
        let price := predict q ⟨.live w,b.delivered,n,0,false⟩
        unless delta == price && delta.held == fresh && old ≤ fresh do
          throw <| IO.userError "price"
        growth := growth+price.grew
        if price.grew == 0 then excess := excess+(n-fresh)
        peak := max peak price.peak
        events := events+1
        slots := slots+price.slots
        puts := puts+price.writes
        c := result.1
        b := result.2
      IO.println s!"{w},{repr pol},{events},{growth},{events-growth},{slots},{puts},{b.tape.base.cells.size},{peak},{excess}"

end Experiments.OBBillStudy
