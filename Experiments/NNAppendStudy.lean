import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.ExtendTable

namespace Experiments.NNAppendStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "denominator,held,peak,writes,extensions,checkedCells,firstImpossible"
  for (d,h,b,r) in [(1,1,2,4),(1,2,3,4),(2,3,6,5),(2,4,5,8),(3,5,7,9),(5,6,9,20),(5,7,14,18),(4,3,5,12)] do
    if pos : 0 < d then
      let p := ratio h b r d pos
      let mut t := seed
      let mut visits := 0
      let mut fail := 0
      for i in [1:15] do
        let ans := seek p t 0 0 t.size
        match oracle p i with
        | none =>
          unless ans.index == t.size do throw <| IO.userError "false solution"
          fail := i
          break
        | some xs =>
          unless ans.index < t.size do throw <| IO.userError "false rejection"
          let updated := Plan.append t ans
          unless row updated i == entry xs do throw <| IO.userError "incorrect entry"
          for j in [0:i] do
            visits := visits+1
            unless row t j == row updated j do throw <| IO.userError "older entry"
          t := updated
      IO.println s!"{d},{h},{b},{r},{t.size-1},{visits},{fail}"

end Experiments.NNAppendStudy
