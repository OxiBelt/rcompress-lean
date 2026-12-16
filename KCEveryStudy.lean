import RCompress.Formats.Deflate.Coupled.BudgetBand
import RCompress.Formats.Deflate.Coupled.PairCosts

open RCompress Deflate Deflate.Coupled

def main : IO Unit := do
  IO.println "bits,literals,in_region,outside_region,first,last"
  let indices := List.range 256
  for k in [92:101] do
    let values := indices.filter (fun i => Pairs.cost i == k)
    let inBand := values.countP (fun i => decide (Band.Region i))
    unless values.all (fun i => (Pairs.model (UInt8.ofNat i)).bitCount [.lit (UInt8.ofNat i)] == k)
      && (k > 96 || inBand == values.length) do throw <| IO.userError "cost"
    let bound (j : Option Nat) := j.map toString |>.getD "-"
    IO.println s!"{k},{values.length},{inBand},{values.length-inBand},{bound values.head?},{bound values.getLast?}"
