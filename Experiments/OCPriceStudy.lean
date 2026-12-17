import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.CompactRequests

namespace Experiments.OCPriceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,transfers,growth,strict,serial,actual,elided"
  for w in [0,1,2,3,7,16,31,1008,32768] do
    let mut casesCount := 0
    let mut grew := 0
    let mut strict := 0
    let mut serial := 0
    let mut actual := 0
    let mut savings := 0
    for pol in [Scheduled.Strategy.terminal,.minimax,.powers] do
      let mut a := Buffer.create (pol.plan w)
      for n in [0,1,2,7,43,0,w-1,w,w+1,5*w+3,131072] do
        let out := Array.replicate n (UInt8.ofNat n)
        let b := Compact.push a out
        let old := a.control.bill
        let fresh := b.control.bill
        let ref := Buffer.Batch.work old fresh n
        let cost := Compact.requests ⟨a.ring,out⟩ fresh.held
        let saving := Compact.saved old fresh n
        unless cost == Compact.work old fresh n && cost+saving == ref &&
            cost ≤ fresh.held && cost ≤ Buffer.Batch.writes old fresh + min n fresh.held do
          throw <| IO.userError "price"
        unless (decide (cost < ref)) == (old.held == fresh.held && fresh.held < n) do
          throw <| IO.userError "strict"
        if old.held < fresh.held then grew := grew+1
        if cost < ref then strict := strict+1
        casesCount := casesCount+1
        serial := serial+ref
        actual := actual+cost
        savings := savings+saving
        a := b
    IO.println s!"{w},{casesCount},{grew},{strict},{serial},{actual},{savings}"

end Experiments.OCPriceStudy
