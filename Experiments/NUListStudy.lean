import RCompress.Algorithms.Reservation.ExactPlanner
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.CompletePolicies

namespace Experiments.NUListStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,depth,candidates,distinct,filtered,denseChecks,earliestPrice,lastPrice"
  let p := fixed 2 3 4
  let s := Levels.twice
  for v in [0,1,2,3,4,5,6,7,8,15,31,32,63,64,126,127,128,255,256,511,512,1024,32768] do
    let L := Levels.depth s v
    let all := if v == 0 then [[]] else (List.range L).map (candidate s v)
    let xs := Trade.frontier s v
    unless xs == all.eraseDups do throw <| IO.userError "canonical"
    let mut checks := 0
    match hit : Plan.build p v with
    | .error _ => throw <| IO.userError "impossible"
    | .ok _ =>
      let c := profile hit
      for k in [0:L] do
        let some path := Plan.solve (impose p c (v-k-1)) v | throw <| IO.userError "missing"
        unless xs.contains path do throw <| IO.userError "not on frontier"
        checks := checks+1
    IO.println s!"{v},{L},{all.length},{xs.length},{all.length-xs.length},{checks},{(xs.headD []).sum},{(xs.getLast?.getD []).sum}"

end Experiments.NUListStudy
