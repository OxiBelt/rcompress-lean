import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.MemoryLower

namespace Experiments.NOBaseStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "d,h,peak,rate,ceilings,histories,events,exactLower,minimumSlack"
  for d in [1,2,4,7] do
    if pos : 0 < d then
      for (h,b,r) in [(d,2*d,8*d),(d+1,2*d+1,8*d),(2*d,3*d,4*d),(3*d,3*d,5*d),
          (3*d,4*d,4*d),(6*d,6*d,9*d)] do
        let p := ratio h b r d pos
        let a := Inverse.factor h b d
        let mut cases := 0
        let mut events := 0
        let mut tight := 0
        let mut slack := none
        for v in [1:12] do
          for xs in candidates p v do
            let high := (a-d)*xs.sum + (a+d)*xs.length
            unless a*v ≤ high do throw <| IO.userError "lower"
            cases := cases+1
            events := events+xs.length
            if a*v == high then tight := tight+1
            slack := some (min (slack.getD high) (high-a*v))
        IO.println s!"{d},{h},{b},{r},11,{cases},{events},{tight},{slack.getD 0}"

end Experiments.NOBaseStudy
