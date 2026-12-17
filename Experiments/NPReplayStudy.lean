import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RecoverSchedule
import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.MarkedHistory

namespace Experiments.NPReplayStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "limit,held,peak,rate,completed,events,terminalPrice,rankBitsRead,probeBitsRead"
  for v in [0,1,15,31,63,64,65,257,4096,32768,131072] do
    for (h,b,r) in [(2,3,4),(2,3,3),(3,4,4),(5,6,4),(7,9,8),(1,2,128)] do
      let p := fixed h b r
      let k := match buildPacked p v with
        | .ok _ => v
        | .error e => e.stop.atSize-1
      let .ok m := buildPacked p k | throw <| IO.userError "packed"
      let .ok s := Plan.build p k | throw <| IO.userError "reference"
      let (xs,bits) := Marks.replay m
      unless xs == Plan.events s.rows k && bits == xs.sum && bits == m.high do
        throw <| IO.userError "replay"
      IO.println s!"{v},{h},{b},{r},{k},{xs.length},{xs.sum},{bits},{m.reads}"

end Experiments.NPReplayStudy
