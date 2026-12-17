import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ScanAccounting
import RCompress.Algorithms.Reservation.PricePointers

namespace Experiments.NPPaidStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "v,h,peak,rate,checked,links,distinctParents,highestPrice,zeroResidual"
  for v in [0,1,2,7,31,127,255,511] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(4,5,4),(8,10,10)] do
      let .ok s := Plan.build (fixed h b r) v | throw <| IO.userError "unreachable"
      let mut tests := 0
      let mut parents := []
      let mut zeros := 0
      for i in [0:v+1] do
        let pre := (Plan.row s.rows i).parent
        let amount := fee s.rows i - i
        unless parents.contains pre do parents := pre::parents
        if amount == 0 then zeros := zeros+1
        for j in [0:v+1] do
          unless (fee s.rows j == amount) == (j == pre) do throw <| IO.userError "link"
          tests := tests+1
      IO.println s!"{v},{h},{b},{r},{tests},{v+1},{parents.length},{fee s.rows v},{zeros}"

end Experiments.NPPaidStudy
