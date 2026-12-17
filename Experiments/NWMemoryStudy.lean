import RCompress.Algorithms.Reservation.UnitSchedules
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ReserveHistory

namespace Experiments.NWMemoryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "limit,kind,positions,unavailablePadding,largestGap,fullHistory,capacity"
  for w in [0,1,2,3,4,7,15,16,31,63,127,255,1024] do
    for (kind,xs) in [("offline",Inverse.Binary.schedule w),("rounded",Joint.schedule 2 3 1 w),
        ("exact",tight w)] do
      let mut a := Buffer.create xs
      let mut pads := 0
      let mut gap := 0
      let mut full := 0
      for i in [0:w+17] do
        let n := min w i
        unless a.ring.used == n && a.ring.cells.size == a.control.bill.held &&
            n ≤ a.ring.cells.size && a.ring.cells.size ≤ w do throw <| IO.userError "space"
        if n == w then full := full+1
        pads := pads+(a.ring.cells.size-n)
        gap := max gap (a.ring.cells.size-n)
        let next := request a.control n
        let old := if a.ring.cells.size < next.bill.held then Buffer.resize a.ring next.bill.held else a.ring
        a := ⟨next,old.put (UInt8.ofNat (5*i+7))⟩
      IO.println s!"{w},{kind},{w+17},{pads},{gap},{full},{a.ring.cells.size}"

end Experiments.NWMemoryStudy
