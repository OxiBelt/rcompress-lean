import RCompress.Algorithms.Reservation.InverseWindows

namespace Experiments.NOWinStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "profile,v,d,held,peak,writes,events,slotWrites,tableRowsAvoided,matchedDP"
  for (kind,v) in [("small",256),("deflate",32768),("frame",131072),("http",2^23),
      ("brotli",2^24-16),("shared",2^62-16)] do
    for (d,h,b,r) in [(1,2,3,4),(2,3,5,9),(8,9,17,81),(4,7,11,17),(1,3,4,5),
        (1,3,3,4),(1,5,7,7),(1,8,10,10)] do
      if pos : 0 < d then
        unless decide (Safe h b r d) do throw <| IO.userError "not direct"
        let some xs := generate h b r d v pos | throw <| IO.userError "absent"
        let p := ratio h b r d pos
        unless top xs.reverse == v && accepts p xs.reverse do throw <| IO.userError "invalid"
        let tested := decide (v ≤ 131072)
        if tested then
          unless some xs.reverse == Plan.solve p v do throw <| IO.userError "different"
        IO.println s!"{kind},{v},{d},{h},{b},{r},{xs.length},{xs.sum},{v+1},{tested}"

end Experiments.NOWinStudy
