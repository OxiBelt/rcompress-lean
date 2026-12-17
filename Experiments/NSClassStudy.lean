import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MinimaxCharacterization

namespace Experiments.NSClassStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,allowance,cost,candidates,certified,competitorChecks,lossTies"
  for v in [0:9] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(4,5,5)] do
      let p := fixed h b r
      let some xs := Regret.solve p v | throw <| IO.userError "feasibility"
      let g := loss p v xs
      let all := (candidates p v).map fun ys => (ys,loss p v ys)
      let mut accepted := 0
      let mut ties := 0
      let mut compared := 0
      for (ys,k) in all do
        let mut good := true
        for (zs,j) in all do
          if j < k || (j == k && zs.sum < ys.sum) then good := false
          compared := compared+1
        if g == k then ties := ties+1
        if good then accepted := accepted+1
        unless good == (xs == ys) do throw <| IO.userError "other"
      unless g ≤ v-1 && accepted == 1 do throw <| IO.userError "bound"
      IO.println s!"{v},{h},{b},{r},{g},{xs.sum},{all.length},{accepted},{compared},{ties}"

end Experiments.NSClassStudy
