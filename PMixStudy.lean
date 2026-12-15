import RCompress.Cost.MixedPrefix
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid

namespace PMixStudy

def run (b n : Nat) : IO Unit := do
  let hist := PM.vectors 4 n
  let mut exact := 0
  let mut certified := 0
  let mut partialCount := 0
  let mut unusual := 0
  let mut regret := 0
  let mut worst := 0
  let mut reverseChanges := 0
  for xs in hist do
    let p := price b xs
    let v := first b xs
    let x := PM.pathCost xs v.depths
    let y := PM.pathCost xs (PM.fast xs b)
    let reverse := first b xs.reverse
    let upper := p*v.gap / 2^b
    unless v.depths.length == n && v.depths.all (fun d => decide (0 < d ∧ d ≤ b)) &&
        PM.area b v.depths + v.gap == 2^b && x ≥ y && x ≤ y+upper && upper < peak xs do
      throw <| IO.userError "regret"
    if x == y then exact := exact+1
    if upper == 0 then certified := certified+1
    if v.gap > 0 then partialCount := partialCount+1
    if v.depths != reverse.depths.reverse then unusual := unusual+1
    if x != PM.pathCost xs.reverse reverse.depths then reverseChanges := reverseChanges+1
    regret := regret+x-y
    worst := max worst (x-y)
  IO.println s!"{b},{n},{hist.length},{exact},{certified},{partialCount},{unusual},{reverseChanges},{regret},{worst}"

end PMixStudy

def main : IO Unit := do
  IO.println "depth,leaves,profiles,optimal,certified,slack,order_changes,cost_changes,gap_total,peak"
  for b in [1:6] do
    for n in [2:8] do
      if n ≤ 2^b then PMixStudy.run b n
