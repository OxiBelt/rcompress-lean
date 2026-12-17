import RCompress.Algorithms.Reservation.GrowthLaw

namespace Experiments.NTLawStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "increase,capacities,targets,comparisons,reachable,largestParent"
  for m in [1,2,3,4,5,7,16,31,64,127,512] do
    let shape := constantIncrease (m-1)
    let mut n := 0
    let mut positive := 0
    for x in [0:257] do
      unless shape.high x == x+m && shape.high x < shape.high (x+1) do
        throw <| IO.userError "limit"
      for y in [0:513] do
        unless decide (shape.parent y ≤ x) == decide (y ≤ shape.high x) do
          throw <| IO.userError "adjoint"
        n := n+1
        if x < y && y ≤ shape.high x then positive := positive+1
    IO.println s!"{m},257,513,{n},{positive},{shape.parent 512}"

end Experiments.NTLawStudy
