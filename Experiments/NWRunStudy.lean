import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ReserveControls

namespace Experiments.NWRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "kind,window,plan,prior,bytes,retained,held,transient,materialized,valid"
  for (label,w,maxLen) in [("empty",0,258),("tiny",7,258),("deflate",32768,258),
      ("zstdProfile",2^23,131072),("brotli",2^24-16,131072)] do
    let p : Limits := ⟨w,3,maxLen⟩
    for (kind,plan) in [("online",Joint.schedule 2 3 1 w),("terminal",Inverse.Binary.schedule w),
        ("powers",doubling w)] do
      for n in [0,1,2,3,7,31,127,1024,4096,32768] do
        let priorBytes := (List.range (min 17 n)).map fun j => UInt8.ofNat (29*j+3)
        let xs := (List.range n).map fun i => UInt8.ofNat (137*i+11)
        let .ok (out,a,credit) := packet p (Buffer.start plan priorBytes) n (xs.map Token.lit) |
          throw <| IO.userError "literal"
        let demand := min w (priorBytes.length+n)
        let prices := atDemand demand plan
        unless out == xs && credit == 0 && a.ring.retained == retain w (priorBytes++xs) &&
            a.ring.cells.size == prices.held && a.control.bill == prices &&
            prices.held ≤ 2*demand && prices.peak ≤ 3*demand && prices.writes ≤ 4*demand do
          throw <| IO.userError "budget"
        IO.println s!"{label},{w},{kind},{priorBytes.length},{n},{a.ring.used},{prices.held},{prices.peak},{prices.writes},true"

end Experiments.NWRunStudy
