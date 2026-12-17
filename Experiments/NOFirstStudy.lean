import RCompress.Algorithms.Reservation.InverseOptimum

namespace Experiments.NOFirstStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "denominator,targets,direct,guardedFallback,failedGuess,rescuedAfterMiss,impossibleAfterMiss,oracleChecks"
  for d in [1,2,3,4,8] do
    if pos : 0 < d then
      let mut count := 0
      let mut guard := 0
      let mut good := 0
      let mut other := 0
      let mut rejected := 0
      let mut tiny := 0
      for h in [d-1,d,d+1,2*d,3*d,4*d,8*d] do
        for b in [2*d-1,2*d,2*d+1,3*d,5*d,9*d] do
          for r in [d,2*d,3*d,4*d,5*d,9*d] do
            let p := ratio h b r d pos
            for v in (List.range 10) ++ [11,13,17,31,32,53,63,127,255,512] do
              let guess := Inverse.choose h b r d v pos
              let base := Plan.solve p v
              unless guess == base do throw <| IO.userError "plan"
              if v ≤ 7 then
                unless guess == oracle p v do throw <| IO.userError "oracle"
                tiny := tiny+1
              count := count+1
              if Inverse.factor h b d < d then guard := guard+1
              else if accepts p (Inverse.path h b d v) then good := good+1
              else if base.isSome then other := other+1
              else rejected := rejected+1
      IO.println s!"{d},{count},{good},{guard},{other+rejected},{other},{rejected},{tiny}"

end Experiments.NOFirstStudy
