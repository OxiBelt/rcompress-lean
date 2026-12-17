import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkFrontier

namespace Experiments.NPChoiceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "limit,h,p,r,price,events,predecessorTests,denseBytes,denseGets,packedBytes,packedGets,denseEfficient,packedEfficient"
  for v in [0,1,2,3,7,15,31,32,63,64,127,256,511,1024,2048,32768,131072] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(4,5,4),(6,7,6),(8,10,10),(16,17,18)] do
      if v > 2048 && h == 1 then continue
      let p := fixed h b r
      let .ok m := buildPacked p v | throw <| IO.userError "planner"
      let (dense,packed) := Marks.model p v m
      let xs := (Marks.replay m).1
      let left := Marks.survives dense packed
      let right := Marks.survives packed dense
      unless (left || right) && dense.gets ≤ 3*v && packed.gets == 2*m.high+1 &&
          packed.bytes == m.bits.size*8 do throw <| IO.userError "accounting"
      IO.println s!"{v},{h},{b},{r},{m.high},{xs.length},{m.probes},{dense.bytes},{dense.gets},{packed.bytes},{packed.gets},{left},{right}"

end Experiments.NPChoiceStudy
