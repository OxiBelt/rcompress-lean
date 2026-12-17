import RCompress.Algorithms.Reservation.MarkedBuild
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.WideLink

namespace Experiments.NRPrevStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "v,held,peak,rate,links,scalarBits,maskedCounts,wordReads,avoidedReads"
  for v in [1,2,7,16,31,32,33,63,64,65,127,511,1024,32768] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(7,10,7)] do
      if h == 1 && v > 1024 then continue
      let p := fixed h b r
      let .ok s := Plan.build p v | throw <| IO.userError "table"
      let .ok m := buildPacked p v | throw <| IO.userError "marks"
      let mut x : Wide.Position := ⟨v,m.high,Wide.begin m.bits m.high⟩
      let mut n := 0
      let mut bits := 0
      for _ in [0:v] do
        if x.index == 0 then break
        let z := Wide.previous m.bits x
        unless z.index == (row s.rows x.index).parent && z.price == fee s.rows z.index &&
            z.latch.loads+z.price/64 == (m.high+63)/64 do throw <| IO.userError "link"
        bits := bits+x.index
        n := n+1
        x := z
      unless bits == m.high && x.index == 0 do throw <| IO.userError "finish"
      IO.println s!"{v},{h},{b},{r},{n},{bits},{x.latch.counts},{x.latch.loads},{x.latch.counts-x.latch.loads}"

end Experiments.NRPrevStudy
