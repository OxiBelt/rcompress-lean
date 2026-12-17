import RCompress.Algorithms.Reservation.LastInvoice

namespace Experiments.NOFinalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "unit,held,peak,r,factor,through,valid,firstFailure,revivals,lastValid,maxEvents"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      for a in [2*d+1,3*d,4*d,7*d] do
        let r := (a*a-1)/(a-d)
        for (h,b) in [(a,a+d),(a+d,a+d)] do
          let p := ratio h b r d pos
          let mut valid := 0
          let mut fail := 0
          let mut last := 0
          let mut revivals := 0
          let mut events := 0
          let mut prev := true
          for y in [1:4097] do
            let xs := Inverse.path h b d y
            let yes := accepts p xs
            if yes then
              unless y ≤ a*r*(a-d)+xs.length*(a*d*(a+d)) do throw <| IO.userError "bound"
              valid := valid+1
              if !prev then revivals := revivals+1
              last := y
              events := max xs.length events
            else if fail == 0 then fail := y
            prev := yes
          IO.println s!"{d},{h},{b},{r},{a},4096,{valid},{fail},{revivals},{last},{events}"

end Experiments.NOFinalStudy
