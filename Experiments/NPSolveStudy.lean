import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkedOptimum

namespace Experiments.NPSolveStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "unit,settings,queries,success,empty,impossible,oracleChecks,largestTarget"
  for d in [1,2,3,5,8,32] do
    if pos : 0 < d then
      let mut n := 0
      let mut answers := 0
      let mut checked := 0
      let mut empty := 0
      for h in [d-1,d,d+1,2*d,3*d,4*d,7*d,9*d] do
        for b in [2*d-1,2*d,2*d+1,3*d,4*d,10*d] do
          for r in [d,2*d,3*d,4*d-1,4*d,4*d+1,7*d] do
            let q := ratio h b r d pos
            for v in (List.range 10) ++ [17,31,32,64,128,256] do
              n := n+1
              let result := solvePacked q v
              unless result == Plan.solve q v do throw <| IO.userError "plan"
              if v ≤ 9 then
                checked := checked+1
                unless result == oracle q v do throw <| IO.userError "enumeration"
              match result with
              | none => pure ()
              | some xs =>
                unless accepts q xs && top xs == v do throw <| IO.userError "solution"
                answers := answers+1
                if xs.isEmpty then empty := empty+1
      IO.println s!"{d},336,{n},{answers},{empty},{n-answers},{checked},256"

end Experiments.NPSolveStudy
