import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkLimits

namespace Experiments.NQBudgetStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "target,held,peak,rate,success,words,forwardBits,forecastBits,actualBits"
  for v in [0,1,2,7,16,31,32,63,128,511,4096,32768] do
    for (h,b,r) in [(1,2,7),(2,3,3),(2,3,4),(3,4,4),(8,9,6)] do
      let a := buildPacked (fixed h b r) v
      let expected := required a
      let actual := observed a
      let (success,buildReads) := match a with
        | .ok m => (true,m.reads)
        | .error e => (false,e.reads)
      unless expected == actual && expected.words > 0 && buildReads ≤ expected.reads do
        throw <| IO.userError "accounting"
      IO.println s!"{v},{h},{b},{r},{success},{expected.words},{buildReads},{expected.reads},{actual.reads}"

end Experiments.NQBudgetStudy
