import RCompress.Algorithms.Reservation.OracleMinimum
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ExtraCaps

namespace Experiments.NSBudgetStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "family,v,source,thresholds,queries,survive,rejected"
  let curves : List (String × Curve) :=
    [("identity",⟨id,fun le => le⟩),
     ("steps",⟨fun n => ((n+3)/4)*7,by intros;omega⟩),
     ("double",⟨fun n => 2*n,fun le => Nat.mul_le_mul_left _ le⟩),
     ("fixed",⟨fun _ => 8,fun _ => Nat.le_refl _⟩)]
  let p := fixed 3 4 4
  for v in [0:11] do
    let all := candidates p v
    for (k,curve) in curves do
      let mut yes := 0
      for xs in all do
        let mut previously := false
        for g in [0:10] do
          let ok := accepts (impose p curve g) xs
          let exact := (List.range' 1 v).all fun n => (atDemand n xs).writes ≤ curve.amount n+g
          unless ok == exact && (!previously || ok) do throw <| IO.userError "cap"
          if ok then yes := yes+1
          previously := ok
      IO.println s!"{k},{v},{all.length},10,{all.length*10},{yes},{all.length*10-yes}"

end Experiments.NSBudgetStudy
