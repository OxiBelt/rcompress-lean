import RCompress.Formats.Zstd.Templates.Schedule.Robust.ParetoPolicies

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "origin,length,localCost,localRisk,robustCost,robustRisk,frontierPoints"
  for a in ([0,2,5,10,19,32,50,79,122,188] : List Origin) do
    for n in [10:42] do
      let x := List.replicate (n-1) (UInt8.ofNat a.val) ++ [UInt8.ofNat (a.val+15)]
      let js := [job x]
      let choices := outcomes none js
      let points := choices.map (fun r => (r.2,regret choices r))
      let front := points.eraseDups.filter fun (c,r) =>
        !(points.any fun (d,q) => decide (d ≤ c ∧ q ≤ r ∧ (d < c ∨ q < r)))
      let free := constrained none js 0
      let best := decideBatch none js
      let check := [(free.cost,free.risk),(best.cost,best.risk)].eraseDups
      unless check.length == front.length && check.all front.contains do
        throw <| IO.userError "frontier"
      IO.println s!"{a.val},{n},{free.cost},{free.risk},{best.cost},{best.risk},{front.length}"
