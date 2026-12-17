import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.PlannerCosts

namespace Experiments.NNTrialStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "limit,held,peak,rate,radix,priceLimit,codeCount,bits,packedBytes,checkedRows"
  for v in [0,1,31,256,32768,131072,8388608,2^24-16,2^62-16] do
    for (h,b,r) in [(2,3,4),(5,7,6),(1,2,v+1)] do
      let p := fixed h b r
      let count := stride v * (priceLimit p v+1)
      let bits := if count ≤ 1 then 0 else (count-1).log2+1
      let bytes := ((v+1)*bits+7)/8
      let mut checked := 0
      if v ≤ 131072 then
        let .ok s := Plan.build p v | throw <| IO.userError "build"
        for c in s.rows do
          let code := Plan.pack v c
          unless code < count && Plan.unpack v code == c do throw <| IO.userError "range"
          checked := checked+1
      IO.println s!"{v},{h},{b},{r},{stride v},{priceLimit p v},{count},{bits},{bytes},{checked}"

end Experiments.NNTrialStudy
