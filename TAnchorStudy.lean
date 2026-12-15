import RCompress.Formats.Container.TileAnchors

open RCompress RCompress.Container Tiles.Aggregate.Anchors

/-- Backward DP over the first target still uncovered. For each anchor,
enumerate its actual reachable interval using the charge function. -/
def oracle (p : Tariff) (t : Nat) : Nat := Id.run do
  let rows := (List.range' 4 100).map fun a =>
    let matchable := targets.filter fun j => delay p a j ≤ t
    (matchable.headD 104,matchable.getLast?.getD 0+1)
  let mut dp := (Array.replicate 105 101).setIfInBounds 104 0
  for j in targets.reverse do
    let mut best := 101
    for (lo,endAt) in rows do
      if lo ≤ j && j < endAt then best := min best (1+dp[endAt]!)
    dp := dp.setIfInBounds j best
  return dp[4]!

def main : IO Unit := do
  IO.println "backward,forward,delay,anchors,bytes,actual_max,all_visits,dp"
  for p in [Tariff.mk 1 1 (by decide) (by decide),⟨2,1,by decide,by decide⟩,
      ⟨1,3,by decide,by decide⟩,⟨4,7,by decide,by decide⟩] do
    let mut previous := 101
    for t in [0:800] do
      let b := t/p.backward
      let f := t/p.forward
      let seeds := table b f
      let goal := oracle p t
      unless goal == seeds.length && goal == fee p t do throw <| IO.userError "oracle"
      if previous == goal then continue
      previous := goal
      let mut peak := 0
      let mut sum := 0
      for j in targets do
        let a := seeds[entry b f j]!
        let charge := delay p a j
        unless charge ≤ t && a == address b f (entry b f j) do throw <| IO.userError "reach"
        peak := max peak charge
        sum := sum+charge
      unless peak == t do throw <| IO.userError "frontier"
      IO.println s!"{p.backward},{p.forward},{t},{seeds.length},{32*seeds.length},{peak},{sum},{goal}"
      if goal == 1 then break
