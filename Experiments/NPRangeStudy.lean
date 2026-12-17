import RCompress.Algorithms.Reservation.ScanAccounting
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.PriceGap

namespace Experiments.NPRangeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "ceiling,h,p,r,words,furthestCost,bitTests,maxJump"
  for v in [0,1,2,31,64,127,511,1024,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(5,6,4),(8,10,10),(1,2,v+1)] do
      if h == 1 && v > 1024 then continue
      let .ok s := Plan.build (fixed h b r) v | throw <| IO.userError "plan"
      let bits := s.rows.foldl (fun t c => mark t c.spent) #[]
      let finalCost := Marks.last s.rows
      let mut feeNow := 0
      let mut counted := 0
      let mut maxSkip := 0
      for i in [0:v] do
        let (value,scans) := Marks.jump bits feeNow finalCost counted
        unless value == fee s.rows (i+1) && scans == value do throw <| IO.userError "gap"
        maxSkip := max maxSkip (value-feeNow)
        counted := scans
        feeNow := value
      unless Marks.jump bits feeNow finalCost counted == (finalCost+1,finalCost) do
        throw <| IO.userError "end"
      IO.println s!"{v},{h},{b},{r},{bits.size},{finalCost},{counted},{maxSkip}"

end Experiments.NPRangeStudy
