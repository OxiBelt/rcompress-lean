import RCompress.Algorithms.Reservation.OnlineLimits

namespace Experiments.NLAllStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "ceiling,traffic,plans,accepted,allStops,localChecks"
  for n in [2:13] do
    for traffic in [1,2,3,4,5,6,7,8] do
      let caps : Budget := ⟨fun k => ⟨2*k,3*k,traffic*k⟩,fun h =>
        ⟨Nat.mul_le_mul_left 2 h,Nat.mul_le_mul_left 3 h,Nat.mul_le_mul_left traffic h⟩⟩
      let mut pass := 0
      let mut localChecks := 0
      for mask in [0:2^(n-1)] do
        let order := n::((List.range' 1 (n-1)).filter fun j => mask.testBit (j-1)).reverse
        let valid := (List.range' 1 n).all (fun k => decide ((atDemand k order).within (caps.cap k)))
        unless accepts caps order == valid do throw <| IO.userError "all lengths"
        localChecks := localChecks+order.length
        if valid then pass := pass+1
      IO.println s!"{n},{traffic},{2^(n-1)},{pass},{n*2^(n-1)},{localChecks}"

end Experiments.NLAllStudy
