import RCompress.Formats.Deflate.Coupled.MissingSeed

open RCompress Deflate Deflate.Dynamic Deflate.Coupled Deflate.Coupled.Pairs
def main : IO Unit := do
  IO.println "position,slack,excess,relaxed,candidates"
  let mut counts := Array.replicate 256 0
  for a in [11:139] do
    for n in [3:7] do
      let b := 255-a-n
      if b < 11 || b > 138 then continue
      for i in [a,a+n] do
        unless Pairs.excess i ≤ 6 do throw <| IO.userError "split"
        counts := counts.modify i (·+1)
  for i in [1:255] do
    let n := counts[i]?.getD 0
    unless (n == 0) == decide (Pairs.excess i > 6) do throw <| IO.userError "seed"
    IO.println s!"{i},{slack i},{Pairs.excess i},{decide (slack i ≤ 6)},{n}"
