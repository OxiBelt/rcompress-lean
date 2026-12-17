import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.EarlyTradeoff

namespace Experiments.NSConflictStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "unit,h,p,r,guard,targets,disagreements,extraWrites,regretReduction,greedyMismatch,depthMismatch"
  for (d,h,b,r) in [(1,2,3,4),(2,3,5,9),(7,8,15,64),(1,3,3,4),(1,3,4,4),
      (1,3,4,5),(1,4,5,4),(1,4,5,6),(1,7,9,7),(1,7,9,9)] do
    if pos : 0 < d then
      let p := ratio h b r d pos
      let guard := decide (Inverse.Safe h b r d)
      let mut diff := 0
      let mut extra := 0
      let mut lower := 0
      let mut wrong := 0
      let mut misses := 0
      for v in [1:257] do
        match hit : Plan.build p v with
        | .error _ => throw <| IO.userError "available"
        | .ok s =>
          let c := profile hit
          let some xs := Regret.solve p v | throw <| IO.userError "missing"
          let ys := (Plan.events s.rows v).reverse
          let (_,g) := Regret.evaluate c xs
          let (_,k) := Regret.evaluate c ys
          if xs != ys then
            unless ys.sum < xs.sum && g < k do throw <| IO.userError "unilateral"
            diff := diff+1
            extra := extra+(xs.sum-ys.sum)
            lower := lower+(k-g)
          if greedy p v != some xs then wrong := wrong+1
          if g+ys.length != v then misses := misses+1
      IO.println s!"{d},{h},{b},{r},{guard},256,{diff},{extra},{lower},{wrong},{misses}"

end Experiments.NSConflictStudy
