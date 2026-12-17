import RCompress.Algorithms.Reservation.InversePayment

namespace Experiments.NOChargeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "d,h,peak,a,rate,steps,smallestSlack,tightExtra"
  for d in [1,2,3,4,7,16,31] do
    for a in [d+1,2*d,3*d,4*d,9*d] do
      for (h,b) in [(a,d+a),(a+d,d+a)] do
        let r := (a*a+(a-d)-1)/(a-d)
        let mut minSlack := none
        let mut atPeak := 0
        for y in [1:1025] do
          let x := parent h b d y
          let s := (Inverse.path h b d x).sum
          let extra := y*d-a*(x+1)
          let bill := (s+y)*d*(a-d)
          let cap := r*(x+1)*(a-d)
          unless (a-d)*s ≤ a*x && bill+d*d ≤ cap do throw <| IO.userError "slack"
          if extra == d then atPeak := atPeak+1
          minSlack := some (min (minSlack.getD cap) (cap-bill))
        IO.println s!"{d},{h},{b},{a},{r},1024,{minSlack.getD 0},{atPeak}"

end Experiments.NOChargeStudy
