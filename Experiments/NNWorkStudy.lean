import RCompress.Algorithms.Reservation.ScanAccounting

namespace Experiments.NNWorkStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "target,slack,quarterBlocks,success,rowsAtStop,lastIndex,probes,upper"
  for v in [0,1,2,3,7,128,512,4096,32768] do
    for q in [0,1,3,7,32] do
      for k in [1,2,3,4] do
        let p : Budget := {
          cap := fun n => ⟨n+q,n*2+q,((n+3)/4)*k*4+q⟩
          monotone := by
            intro i j le
            have blocks : (i+3)/4 ≤ (j+3)/4 := by omega
            have mul := Nat.mul_le_mul_right k blocks
            simp only [Bill.within]
            omega
        }
        let limit := 2*v-1
        match Plan.build p v with
        | .ok t =>
          let last := (row t.rows v).parent
          unless t.rows.size == v+1 && t.probes == v+last && t.probes ≤ limit do
            throw <| IO.userError "hit work"
          IO.println s!"{v},{q},{k},true,{t.rows.size},{last},{t.probes},{limit}"
        | .error f =>
          unless f.atSize ≤ v && f.probes == 2*f.atSize-1 && f.probes ≤ limit do
            throw <| IO.userError "miss work"
          IO.println s!"{v},{q},{k},false,{f.atSize},{f.atSize},{f.probes},{limit}"

end Experiments.NNWorkStudy
