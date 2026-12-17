import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.OneReserve

namespace Experiments.NWOnceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,kind,steps,resizes,verifiedReads,rolls,writes,finalPeak"
  for w in [0,1,2,3,4,7,8,15,16,31,64,127,257,511,4096] do
    for (name,xs) in [("early",Joint.schedule 2 3 1 w),("late",Inverse.Binary.schedule w),
        ("powers",doubling w)] do
      let mut a := Buffer.create xs
      let mut grows := 0
      let mut reads := 0
      let mut rotations := 0
      let pattern := fun i => UInt8.ofNat (19*i+17*i/13+91)
      let steps := 3*w+11
      for i in [0:steps] do
        let old := a.control.bill.held
        a := Buffer.put a (pattern i)
        if old != a.ring.cells.size then grows := grows+1
        if a.ring.cursor == 0 && 0 < w && w ≤ i+1 then rotations := rotations+1
        unless a.ring.used == min w (i+1) && a.control.bill == atDemand (min w (i+1)) xs do
          throw <| IO.userError "size"
        let ds := if w ≤ 127 then List.range' 1 a.ring.used else [1,2,3,w/2,w-1,w,a.ring.used]
        for d in ds do
          if d == 0 || a.ring.used < d then continue
          unless a.ring.read d == pattern (i+1-d) do throw <| IO.userError "stale"
          reads := reads+1
      unless grows == xs.length && a.control.bill.writes == xs.sum do throw <| IO.userError "cost"
      IO.println s!"{w},{name},{steps},{grows},{reads},{rotations},{a.control.bill.writes},{a.control.bill.peak}"

end Experiments.NWOnceStudy
