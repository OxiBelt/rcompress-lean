import RCompress.Algorithms.Reservation.InverseLevels

namespace Experiments.NTApplyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "d,h,b,r,targets,comparisons,largestStep,totalPrice"
  for (d,h,b,r) in [(1,2,3,4),(1,3,3,4),(1,3,4,5),(1,8,9,10),(2,3,5,9),
      (8,9,17,81),(16,31,47,65)] do
    if pos : 0 < d then
      if room : d ≤ Inverse.factor h b d then
        let p := ratio h b r d pos
        let s := Levels.rational h b d pos room
        unless decide (Inverse.Safe h b r d) do throw <| IO.userError "guard"
        let mut checked := 0
        let mut high := 0
        let mut cost := 0
        for x in [0:2049] do
          let xs := Levels.chain s x
          let y := s.high x
          unless xs == Inverse.path h b d x && Reservation.reach p x xs.sum == y do
            throw <| IO.userError "local rate"
          for z in [x,x+1,y-1,y,y+1] do
            unless decide (Can p x xs.sum z) == decide (x < z ∧ z ≤ y) do
              throw <| IO.userError "reach"
            checked := checked+1
          high := max high (y-x)
          cost := cost+xs.sum
        IO.println s!"{d},{h},{b},{r},2049,{checked},{high},{cost}"

end Experiments.NTApplyStudy
