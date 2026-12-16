import RCompress.Formats.Zstd.Reverse.DeferredLiteral

open RCompress Zstd Backward.Deferred

def main : IO Unit := do
  IO.println "run,prior,entries,probes,changed_fees,scanned_if_scalar,scanned_if_fused"
  for k in [0,1,2,3,4,15,16,32,256,4096,131071] do
    for p in [0,1] do
      let mut changes := 0
      let mut count := 0
      let xs : Pending := [⟨.zero,1,false,false⟩,⟨.one 1,4,false,false⟩,⟨.two 4 1,8,false,true⟩]
      let result := runLiterals xs k
      for a in [1:10] do
        for b in [1:10] do
          for c in [1:10] do
            let r : Repeats := ⟨a,b,c⟩
            let fee := due result r p
            unless fee == due xs r (p+k) do throw <| IO.userError "literal"
            count := count+1
            if fee != due xs r p then changes := changes+1
      let once := if k == 0 then 0 else xs.length
      IO.println s!"{k},{p},{xs.length},{count},{changes},{k*xs.length},{once}"
