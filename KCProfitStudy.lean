import RCompress.Formats.Deflate.Coupled.PairPenalty

open RCompress Deflate.Coupled
def main : IO Unit := do
  IO.println "literal,unit_bits,chosen_bits,unit_bytes,minimum_bytes,saved_bytes,requires_wider"
  let mut total := 0
  for i in [:256] do
    let x := UInt8.ofNat i
    let n := ((Pairs.model x).raw [.lit x]).length
    let best := (Band.encode x).length
    let yes := decide (Pairs.Forced i)
    unless best == Band.optimum x && n == best+(if yes then 1 else 0) &&
        (!yes || usedBits (Band.chooseModel x) x ≥ 3) do throw <| IO.userError "penalty"
    total := total+n-best
    IO.println s!"{i},{Pairs.cost i},{Band.bits x},{n},{best},{n-best},{yes}"
  unless total == 52 do throw <| IO.userError "total"
