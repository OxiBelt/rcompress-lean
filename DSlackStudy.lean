import RCompress.Experiments.SupportTies
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.PM

namespace DSlackStudy

def run (n depth : Nat) : IO Unit := do
  let trees := admissible (n+1) depth
  let hist := vectors 3 n
  let mut pairs := 0
  let mut equality := 0
  let mut floorHits := 0
  let mut worst := 0
  let mut gapHit := 0
  for ws in hist do
    let low := pathCost ws (sparse ws depth)
    let some floor := ws.min? | throw <| IO.userError "empty"
    let holes := sparse (0::ws) depth
    unless low == pathCost (0::ws) holes do throw <| IO.userError "zero price"
    for ls in trees do
      let x := pathCost ws ls
      let y := pathCost (0::ws) ls
      unless low ≤ x && low ≤ y && (n == 1 || (low+floor ≤ x && low+floor ≤ y)) do
        throw <| IO.userError "slack"
      pairs := pairs+2
      equality := equality + (x == low).toNat + (y == low).toNat
      floorHits := floorHits + (x == low+floor).toNat + (y == low+floor).toNat
      worst := max worst (max x y-low)
      if floor > 1 then
        gapHit := gapHit + (x == low+floor).toNat + (y == low+floor).toNat
  IO.println s!"{depth},{n},{hist.length},{trees.length},{pairs},{equality},{floorHits},{gapHit},{worst}"

end DSlackStudy

def main : IO Unit := do
  IO.println "depth,observed,histograms,trees,bills,ties,at_floor,at_floor_above_one,max_gap"
  for b in [1:5] do
    for n in [1:6] do
      if n+1 ≤ 2^b then DSlackStudy.run n b
