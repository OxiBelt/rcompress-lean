import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.CursorSchedule

namespace Experiments.NWStateStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "window,plans,demands,allocations,repeatedAtCapacity,zeroStarts"
  for w in [0:13] do
    let all := schedules w
    let mut count := 0
    let mut events := 0
    let mut finalHits := 0
    for xs in all do
      let mut c := Buffer.init xs
      unless c.bill == Reservation.empty && c.pending.reverse == xs do throw <| IO.userError "root"
      for i in [0:w+8] do
        unless c.bill == atDemand (min w i) xs && c.pending.isEmpty == (c.bill.held == w) do
          throw <| IO.userError "ready"
        let next := request c (min w i)
        if next.bill.held != c.bill.held then events := events+1
        if i ≥ w then
          unless c == next do throw <| IO.userError "exhausted"
          finalHits := finalHits+1
        c := next
        count := count+1
    IO.println s!"{w},{all.length},{count},{events},{finalHits},{all.length}"

end Experiments.NWStateStudy
