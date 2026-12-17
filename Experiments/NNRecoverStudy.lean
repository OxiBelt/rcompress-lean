import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RecoverSchedule

namespace Experiments.NNRecoverStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "ceiling,held,peak,writes,queries,returned,maximum,terminalWrites"
  for limit in [0,1,63,257,4096,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(5,7,6),(1,2,limit+1)] do
      let p := fixed h b r
      let .ok s := Plan.build p limit | throw <| IO.userError "existence"
      let mut length := 0
      let mut peak := 0
      let sizes := if h == 1 && limit > 257 then [0,1,2,limit/2,limit] else List.range (limit+1)
      for i in sizes do
        let xs := Plan.events s.rows i
        unless xs.length ≤ i && xs.sum == (row s.rows i).spent && top xs.reverse == i do
          throw <| IO.userError "trace"
        if i ≤ 11 then
          unless oracle p i == some xs.reverse do throw <| IO.userError "oracle"
        length := length+xs.length
        peak := max peak xs.length
      IO.println s!"{limit},{h},{b},{r},{sizes.length},{length},{peak},{(row s.rows limit).spent}"

end Experiments.NNRecoverStudy
