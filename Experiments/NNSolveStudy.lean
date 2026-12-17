import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ExactPlanner

namespace Experiments.NNSolveStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "denominator,maximum,profiles,targets,feasible,refused,histories"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      let mut positive := 0
      let mut runs := 0
      let mut costs := 0
      let mut profiles := 0
      for h in [d-1,d,2*d-1,2*d,2*d+1] do
        for b in [2*d-1,2*d,2*d+1,3*d,4*d] do
          for r in [d-1,2*d,3*d,4*d-1,4*d,4*d+1,6*d] do
            let p := ratio h b r d pos
            profiles := profiles+1
            for v in [0:11] do
              let ans := Plan.solve p v
              unless ans == oracle p v do throw <| IO.userError "disagreement"
              runs := runs+1
              if ans.isSome then positive := positive+1
              costs := costs+(if v == 0 then 1 else 2^(v-1))
      IO.println s!"{d},10,{profiles},{runs},{positive},{runs-positive},{costs}"

end Experiments.NNSolveStudy
