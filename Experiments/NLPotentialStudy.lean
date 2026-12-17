import RCompress.Algorithms.Reservation.BudgetPotential

namespace Experiments.NLPotentialStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "denominator,oldCapacity,extensions,floorMinScaledRise,atBoundary"
  for d in [1,2,3,4,8,16,32] do
    let r := 4*d-1
    for x in [8*d,9*d,12*d,16*d,24*d,32*d] do
      let mut choices := 0
      let mut least := 1000000
      let mut exactBound := 0
      for s in [x:3*x+1] do
        let cap := r*(x+1)/d - s
        for y in ([x+1,(x+cap)/2,cap] : List Nat).eraseDups do
          if x < y && y ≤ cap then
            let a := 8*d*(s+y)*x
            let b := 8*d*s*y
            unless b+x*y ≤ a do throw <| IO.userError "potential"
            least := min least ((a-b)/(x*y))
            if y == cap then exactBound := exactBound+1
            choices := choices+1
      IO.println s!"{d},{x},{choices},{least},{exactBound}"

end Experiments.NLPotentialStudy
