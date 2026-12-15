import RCompress.Cost.SlotProbes

open RCompress PrefixCode PrefixCode.Dual
namespace PThresholdStudy

def run (b : Nat) : IO Unit := do
  let mut checked := 0
  let mut ties := 0
  let mut shifted := 0
  let mut largest := 0
  let ds := List.range' 1 b
  for f in [1:33] do
    let samples := (0::ds.flatMap fun d =>
      let price := Bid.atLevel f d
      [price-1,price,price+1]).eraseDups
    for p in samples do
      let best := tax b p (2^b*f)
      let old := Bid.choose b p f
      let proposed := Bid.choose b (p+1) f
      let optimal := ds.filter fun d => ds.all fun other => best d ≤ best other
      unless optimal.getLast? == some old && old ≤ proposed && proposed ≤ old+1 &&
          decide (Stable b (p+1) (2^b*f) old) do throw <| IO.userError "depth"
      if old != proposed then
        shifted := shifted+1
        unless Bid.atLevel f proposed == p+1 && (p+1)*Bid.rebate b p f == 2^b*f do
          throw <| IO.userError "value"
      if optimal.length > 1 then ties := ties+1
      largest := max largest optimal.length
      checked := checked+1
  IO.println s!"{b},{checked},{ties},{shifted},{largest}"

end PThresholdStudy

def main : IO Unit := do
  IO.println "depth,probes,ties,steps,max_minimizers"
  for b in [1:16] do PThresholdStudy.run b
