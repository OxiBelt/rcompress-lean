import RCompress.Cost.GapDecision
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid

namespace PSealStudy

def run (b n : Nat) : IO Unit := do
  let hist := PM.vectors 4 n
  let mut closed := 0
  let mut exact := 0
  let mut worst := 0
  let mut reach := 0
  let mut gain := 0
  let mut alternate := 0
  let mut reverseWins := 0
  for xs in hist do
    let v := first b xs
    let ds := build b xs
    let up := build b xs.reverse
    let pre := PM.pathCost xs v.depths
    let x := PM.pathCost xs ds
    let rev := PM.pathCost xs.reverse up
    let y := PM.pathCost xs (PM.fast xs b)
    unless ds.length == n && ds.all (fun d => decide (0 < d ∧ d ≤ b)) &&
        used ds b == 2^b && x ≤ pre && y ≤ x && (x == pre) == (v.gap == 0) &&
        (pre == y) == (v.gap == 0) && x < y+peak xs && (v.gap == 0 || x+1 < y+peak xs) do
      throw <| IO.userError "fill"
    if x == y then exact := exact+1
    if v.gap == 0 then closed := closed+1
    if v.gap > 0 && x > y && x+2 == y+peak xs then reach := reach+1
    if x != rev then alternate := alternate+1
    if min x rev == y then reverseWins := reverseWins+1
    gain := gain + pre - x
    worst := max worst (x-y)
  IO.println s!"{b},{n},{hist.length},{closed},{exact},{gain},{worst},{reach},{alternate},{reverseWins}"

end PSealStudy

def main : IO Unit := do
  IO.println "depth,leaves,profiles,full,optimal,saved,max_gap,tight_positive,reverse_diff,either"
  for b in [1:6] do
    for n in [2:8] do
      if n ≤ 2^b then PSealStudy.run b n
