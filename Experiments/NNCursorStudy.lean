import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ForwardCursor

namespace Experiments.NNCursorStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "size,held,peak,writes,completed,uniqueFailures,cursorTests,restartTests"
  for v in [7,31,511,4096,32768] do
    for (h,a,r) in [(1,2,8),(2,3,4),(2,3,3),(3,5,4),(4,5,6)] do
      let p := fixed h a r
      let mut s := root
      let mut reset := 0
      for _ in [0:v] do
        let ans := scan p s
        if ans.index ≥ s.rows.size then break
        if v ≤ 511 then
          let check := seek p s.rows 0 0 s.rows.size
          unless check.index == ans.index && check.cost == ans.cost do
            throw <| IO.userError "restart found another answer"
        reset := reset+ans.index+1
        s := record s ans
        unless s.probes+1 == s.rows.size+s.cursor do throw <| IO.userError "account"
      IO.println s!"{v},{h},{a},{r},{s.rows.size-1},{s.cursor},{s.probes},{reset}"

end Experiments.NNCursorStudy
