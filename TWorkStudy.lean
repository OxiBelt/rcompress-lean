import RCompress.Formats.Container.TradeWork

open RCompress RCompress.Container Placement Trade Trade.Sweep

namespace TWorkStudy

def monotone (n stride : Nat) := (List.range n).map fun i => witness (i/stride)

def run (n m : Nat) : IO Unit := do
  let k := n+m
  let worst := traffic (wing (n-1)) (wing (m-1))
  let mut count := 0
  let mut largest := 0
  for p in [1,2,3,5,64] do
    for q in [1,2,3,5,64] do
      let a := monotone n p
      let b := monotone m q
      let w := traffic a b
      unless w.heads ≤ 2*(k-1) && w.pulled ≤ k && w.keys ≤ 5*k &&
          combine a b == frontier (b.reverse++a) do throw <| IO.userError "work"
      count := count+1
      largest := max largest w.heads
  unless worst.heads == 2*(k-1) && worst.pulled == k && worst.keys == 5*k do
    throw <| IO.userError "sharp"
  IO.println s!"{n},{m},{count},{largest},{worst.heads},{worst.keys},{k*k}"

end TWorkStudy

def main : IO Unit := do
  IO.println "early,late,examples,max_observed_heads,witness_heads,witness_slots,all_pairs"
  for n in [1,2,4,8,16,32,128,256] do
    for m in [1,2,3,8,16,32,64,256] do TWorkStudy.run n m
