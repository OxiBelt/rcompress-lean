import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ExactPolicySweep

namespace Experiments.NUShortStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,allowances,feasible,negative,checked,improvements,largestPlateau"
  let p := fixed 2 3 4
  let s := Levels.twice
  for v in [0:14] do
    let prices := (Array.range (v+1)).map (Regret.baseline p)
    let all := (candidates p v).map fun xs =>
      (xs,worst (fun i => (atDemand i xs).writes-prices[i]!) (List.range' 1 v))
    let mut tested := 0
    let mut yes := 0
    let mut changes := 0
    let mut current := 0
    let mut longest := 0
    let mut prev := none
    for charge in [0:4*v+2] do
      let fitting := all.filter (fun (xs,_) => xs.sum ≤ charge)
      let out := Trade.pick s v charge
      match out with
      | none => unless fitting.isEmpty do throw <| IO.userError "missing"
      | some path =>
        let g := worst (fun i => (atDemand i path).writes-prices[i]!) (List.range' 1 v)
        unless fitting.contains (path,g) do throw <| IO.userError "escape"
        for (ys,k) in fitting do
          tested := tested+1
          unless g < k || (g == k && path.sum ≤ ys.sum) do throw <| IO.userError "better"
        if prev != out then
          current := 0
          changes := changes+1
        yes := yes+1
        current := current+1
        longest := max longest current
      prev := out
    IO.println s!"{v},{4*v+2},{yes},{4*v+2-yes},{tested},{changes},{longest}"

end Experiments.NUShortStudy
