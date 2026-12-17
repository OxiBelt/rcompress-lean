import RCompress.Algorithms.Reservation.InverseObstruction

namespace Experiments.NOBarrierStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "d,h,peak,a,r,exponent,events,firstRejectedEvent,finalRejected"
  for d in [1,2] do
    if pos : 0 < d then
      for a in [2*d+1:4*d+3] do
        let r := (a*a-1)/(a-d)
        let k := exponent (a*r*(a-d)) (a*d*(a+d))
        let v := Inverse.obstruction a r d
        for (h,b) in [(a,a+d),(a+d,a+d)] do
          let xs := forward h b d v
          let p := ratio h b r d pos
          let mut first := 0
          let mut count := 0
          let mut prev := 0
          let mut spent := 0
          let mut last := false
          for y in xs do
            count := count+1
            last := !(decide (Can p prev spent y))
            if last && first == 0 then first := count
            prev := y
            spent := spent+y
          unless 0 < first && prev == v && xs.length ≤ k+1 do throw <| IO.userError "witness"
          IO.println s!"{d},{h},{b},{a},{r},{k},{xs.length},{first},{last}"

end Experiments.NOBarrierStudy
