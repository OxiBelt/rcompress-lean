import RCompress.Formats.Zstd.Templates.Workload

open RCompress Zstd Templates Huffman

def main : IO Unit := do
  IO.println "start,first_plain_tie,strict_two,local_missed,max_loss"
  for a in List.finRange 241 do
    let mut ties := 0
    let mut yes := 0
    let mut missed := 0
    let mut maxLoss := 0
    for n in [2:65] do
      for m in [2:65] do
        let plain := storedPair n m
        let installBoth := 6+installCost a n+reuseCost m
        let baseline := if installCost a n < storedCost n then
            6+installCost a n+min (reuseCost m) (storedCost m) else
            6+storedCost n+min (installCost a m) (storedCost m)
        if installCost a n == storedCost n then ties := ties+1
        if installBoth < plain then yes := yes+1
        unless decide (installBoth < plain) ==
            decide (10+Reduction.bound a < (n+1)/2+(m+1)/2) do throw <| IO.userError "price"
        if installBoth < baseline then missed := missed+1
        maxLoss := max maxLoss (baseline-installBoth)
    IO.println s!"{a.val},{ties},{yes},{missed},{maxLoss}"
