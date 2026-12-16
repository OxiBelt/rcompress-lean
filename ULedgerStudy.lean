import RCompress.Formats.Zstd.Reverse.DeferredLedger

open RCompress Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "length,distance,entries,live,paid,carry,probes"
  let full : Pending := [⟨.zero,1,false,false⟩,⟨.one 1,3,false,false⟩,⟨.two 3 1,4,true,true⟩]
  for n in [:4] do
    let xs := full.take n
    for d in [1,2,3,4,8,127] do
      let (left,fee) := collect d xs
      let split := xs.map (fun x => x.update d)
      unless left == split.filterMap Result.pending && fee == (split.map Result.settled).sum &&
          (Deferred.attach d false xs).1.length ≤ 3 do throw <| IO.userError "scan"
      let mut count := 0
      for a in [1:8] do
        for b in [1:8] do
          for c in [1:8] do
            let r : Repeats := ⟨a,b,c⟩
            unless fee+due left r 0 == due xs (Zstd.move r d) 0 &&
                fee+due left r 1 == due xs (Zstd.move r d) 0 do throw <| IO.userError "ledger"
            count := count+2
      IO.println s!"{n},{d},{split.length},{left.length},{fee},{(Deferred.attach d false xs).1.length},{count}"
