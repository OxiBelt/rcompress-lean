import RCompress.Algorithms.Reservation.ExpansionCount

namespace Experiments.NLIndexStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "denominator,steps,validSteps,lastCapacity,cumulativeWrites,index,boundBits"
  for d in [1,2,3,4,5,8,16,32,64,128] do
    let r := 4*d-1
    for steps in [4,8,16,32,64,128] do
      let mut x := 0
      let mut paid := 0
      let mut index := 0
      let mut accepted := 0
      for _ in [0:steps] do
        let y := r*(x+1)/d - paid
        if y ≤ x then break
        index := if 8*d ≤ x then index+1 else 0
        paid := paid+y
        x := y
        unless index*x ≤ 8*d*paid && x+1 ≤ 32*d*4^index do throw <| IO.userError "certificate"
        accepted := accepted+1
      let boundBits := (32*d*4^index).log2+1
      IO.println s!"{d},{steps},{accepted},{x},{paid},{index},{boundBits}"

end Experiments.NLIndexStudy
