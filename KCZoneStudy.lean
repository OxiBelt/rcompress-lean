import RCompress.Formats.Deflate.Coupled.MarkedZone

open RCompress Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "literal,longs_before,minimum_slots,possible,one_extra"
  let mut total := 0
  for i in [:256] do
    let cost (a : Nat) := i-138*a+(255-i-138*(2-a))+2
    let best := [0,1,2].minOn cost (by decide)
    let yes := decide (Region i)
    unless yes == decide (cost best ≤ 16) do throw <| IO.userError "geometry"
    if yes then total := total+1
    IO.println s!"{i},{best},{cost best},{yes},{decide (cost best ≤ 17)}"
  unless total == 80 do throw <| IO.userError "count"
