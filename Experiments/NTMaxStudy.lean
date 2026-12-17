import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MaximalPolicy

namespace Experiments.NTMaxStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "v,lowerBound,price,competingSchedules,tiedOnExcess,moreExpensive,earlierLastParent"
  let s := Levels.twice
  let p := fixed 2 3 4
  for v in [1:15] do
    let level := Levels.depth s v
    let prev := edge s (level-1)
    let xs := v::Levels.chain s prev
    let mut ties := 0
    let mut strict := 0
    let mut earlier := 0
    let all := candidates p v
    for ys in all do
      let mut g := 0
      for i in [1:v+1] do
        g := max g ((atDemand i ys).writes-Levels.fee s i)
      if top ys.tail < prev then earlier := earlier+1
      unless v-level ≤ g do throw <| IO.userError "excess"
      if g == v-level then
        ties := ties+1
        unless prev ≤ top ys.tail && xs.sum ≤ ys.sum do throw <| IO.userError "parent"
        if xs.sum < ys.sum then strict := strict+1
    unless ties == strict+1 do throw <| IO.userError "tie"
    IO.println s!"{v},{v-level},{xs.sum},{all.length},{ties},{strict},{earlier}"

end Experiments.NTMaxStudy
