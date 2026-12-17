import RCompress.Algorithms.Reservation.ExactMaximum

namespace Experiments.NTEqStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "step,v,price,depth,regret,skippedCapacities,oracleChecked"
  for m in [1,2,3,7,17,63] do
    let s := constantIncrease (m-1)
    let p : Budget := {
      cap := fun n => ⟨n+(m-1),2*n+m,(n+m)*(n+m)⟩
      monotone := by
        intro i j le
        exact ⟨by dsimp;omega,by dsimp;omega,
          Nat.mul_le_mul (Nat.add_le_add_right le m) (Nat.add_le_add_right le m)⟩
    }
    for v in [0,1,2,3,4,7,8,15,31,127,256,511] do
      let xs := Levels.policy s v
      unless Regret.solve p v == some xs && xs.length == Levels.depth s v do
        throw <| IO.userError "minimum"
      let small := decide (v ≤ 8)
      if small then
        unless exhaustive p v == some xs && loss p v xs == v-xs.length do
          throw <| IO.userError "oracle"
      IO.println s!"{m},{v},{xs.sum},{xs.length},{v-xs.length},{v-xs.length},{small}"

end Experiments.NTEqStudy
