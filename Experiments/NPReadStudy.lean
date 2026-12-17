import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.PriceRecovery

namespace Experiments.NPReadStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "ceiling,h,p,r,levels,reads,rootCost,savedPrefixReads"
  for v in [0,1,2,15,63,127,511,1024,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(4,5,4),(5,8,7),(1,2,v+1)] do
      if h == 1 && 1024 < v then continue
      let p := fixed h b r
      let .ok s := Plan.build p v | throw <| IO.userError "plan"
      let .ok m := buildPacked p v | throw <| IO.userError "packed"
      let mut ptr : Pointer := ⟨v,m.high,0⟩
      let mut prefixCharge := 0
      let mut levels := 0
      for _ in [0:v] do
        if ptr.index == 0 then break
        let nxt := Marks.back m.bits ptr
        unless nxt.index == (row s.rows ptr.index).parent && nxt.cost == fee s.rows nxt.index &&
            nxt.reads+nxt.cost == m.high && nxt.index < ptr.index do
          throw <| IO.userError "pointer"
        levels := levels+1
        prefixCharge := prefixCharge+ptr.cost+(ptr.cost-ptr.index)
        ptr := nxt
      unless ptr.index == 0 && ptr.cost == 0 && ptr.reads == m.high do throw <| IO.userError "end"
      IO.println s!"{v},{h},{b},{r},{levels},{ptr.reads},{ptr.cost},{prefixCharge-ptr.reads}"

end Experiments.NPReadStudy
