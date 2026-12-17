import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.MeterControl

namespace Experiments.NWTraceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "ceiling,kind,events,charged,checkedPositions,peak,liveMax,workRate16"
  for w in [0,1,2,15,32,63,257,4096,32768] do
    for (k,xs) in [("offline",Inverse.Binary.schedule w),("rounded",Joint.schedule 2 3 1 w),
        ("powers",doubling w)] do
      let mut c := Buffer.init xs
      let mut total := 0
      let mut live := 0
      let mut transient := 0
      let mut high := 0
      for n in [1:w+1] do
        let next := request c (n-1)
        let paid := materialize c.bill.held next.bill.held
        unless next.bill.writes == c.bill.writes+paid && next.bill.held ≤ 2*n &&
            next.bill.peak ≤ 3*n && next.bill.writes ≤ 4*n do throw <| IO.userError "budget"
        total := total+paid
        live := max live next.bill.held
        transient := max transient next.bill.peak
        high := max high ((total*16+n-1)/n)
        c := next
      unless total == xs.sum && live == w do throw <| IO.userError "ceiling"
      IO.println s!"{w},{k},{xs.length},{total},{w},{transient},{live},{high}"

end Experiments.NWTraceStudy
