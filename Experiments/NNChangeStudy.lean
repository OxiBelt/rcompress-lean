import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.StablePrefix

namespace Experiments.NNChangeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "v,h,p,r,preserved,losses,parentGap,excess,largest"
  for v in [1,2,3,4,7,8,15,16,31,32,63,64,511,4096,32768] do
    for (h,b,r) in [(2,3,4),(3,4,4),(5,7,6),(8,10,10)] do
      let p := fixed h b r
      let .ok s := Plan.build p v | throw <| IO.userError "plan"
      let path := (Plan.events s.rows v).reverse
      let mut keep := 0
      let mut gaps := 0
      let mut cost := 0
      let mut high := 0
      for i in [1:v+1] do
        let xs := clip i path
        let c := row s.rows i
        let gap := top xs.tail-c.parent
        let delta := xs.sum-c.spent
        unless accepts p xs && (top xs.tail == c.parent) == (xs == (Plan.events s.rows i).reverse) &&
            c.spent+gap ≤ xs.sum do throw <| IO.userError "prefix"
        if delta == 0 then keep := keep+1
        gaps := gaps+gap
        cost := cost+delta
        high := max high delta
      IO.println s!"{v},{h},{b},{r},{keep},{v-keep},{gaps},{cost},{high}"

end Experiments.NNChangeStudy
