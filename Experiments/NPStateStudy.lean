import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkedState

namespace Experiments.NPStateStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "h,p,r,limit,completed,price,words,cursor,bitTests,probes,exhausted"
  for v in [0,1,7,63,127,511,4096,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(4,5,4),(2,3,3),(1,2,27),(7,9,8)] do
      let q := fixed h b r
      let mut s := root
      let mut m := seedState
      let mut failed := false
      for _ in [0:v] do
        let (a,reads) := Marks.inspect q m
        unless a == scan q s do throw <| IO.userError "different scan"
        if a.index == m.size then
          unless reads == m.high do throw <| IO.userError "terminal reads"
          failed := true
          break
        m := Marks.update m a reads
        s := record s a
        unless m.size == s.rows.size && m.cursor == s.cursor && m.probes == s.probes &&
            m.high == Marks.last s.rows && m.reads == fee s.rows s.cursor &&
            m.bits.size == m.high/64+1 do throw <| IO.userError "scalar"
      IO.println s!"{h},{b},{r},{v},{m.size-1},{m.high},{m.bits.size},{m.cursor},{m.reads},{m.probes},{failed}"

end Experiments.NPStateStudy
