import RCompress.Algorithms.Reservation.ExactPlanner
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ParentLevels

namespace Experiments.NTDepthStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "family,stride,targets,maximumDepth,priceTotal,oracleChecks"
  for (label,m,s) in [("double",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",3,constantIncrease 2),("linear",32,constantIncrease 31)] do
    let policy : Budget := {
      cap := fun n => ⟨n+(m-1),2*n+m,(n+m)*(n+m)⟩
      monotone := by
        intro i j le
        have w := Nat.mul_le_mul (Nat.add_le_add_right le m) (Nat.add_le_add_right le m)
        exact ⟨by dsimp;omega,by dsimp;omega,w⟩
    }
    let p := if label == "double" then fixed 2 3 4 else policy
    let .ok t := Plan.build p 511 | throw <| IO.userError "source"
    let mut last := 0
    let mut total := 0
    for v in [0:512] do
      let xs := Levels.chain s v
      unless xs.length ≥ last && xs.length == Levels.depth s v &&
          xs == (Plan.events t.rows v).reverse do throw <| IO.userError "chain"
      if v ≤ 10 then
        unless oracle p v == some xs do throw <| IO.userError "oracle"
      last := xs.length
      total := total+xs.sum
    IO.println s!"{label},{m},512,{last},{total},11"

end Experiments.NTDepthStudy
