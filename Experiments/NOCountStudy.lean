import RCompress.Algorithms.Reservation.LeastGrowth

namespace Experiments.NOCountStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "unit,profiles,targets,accepted,infeasiblePath,admissibleHistories,eventTies,bothTies"
  for d in [1,2,3,4,7] do
    if pos : 0 < d then
      let mut profiles := 0
      let mut hit := 0
      let mut total := 0
      let mut tie := 0
      let mut both := 0
      for (h,b) in [(d,2*d),(d+1,3*d),(2*d,3*d),(3*d,3*d),(4*d,6*d),(8*d,10*d)] do
        for r in [2*d,3*d,4*d,5*d,9*d] do
          let p := ratio h b r d pos
          profiles := profiles+1
          for v in [0:12] do
            let xs := Inverse.path h b d v
            let accepted := accepts p xs
            if accepted then hit := hit+1
            for ys in candidates p v do
              total := total+1
              unless xs.length ≤ ys.length && (!accepted || xs.sum ≤ ys.sum) do
                throw <| IO.userError "domination"
              if accepted && xs.length == ys.length then
                tie := tie+1
                if xs.sum == ys.sum then
                  unless xs == ys do throw <| IO.userError "multiple minima"
                  both := both+1
      IO.println s!"{d},{profiles},{profiles*12},{hit},{profiles*12-hit},{total},{tie},{both}"

end Experiments.NOCountStudy
