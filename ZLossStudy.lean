import RCompress.Formats.Zstd.Joint.IssueRegret

open RCompress LZ Wave Zstd Zstd.Joined Stored

def main : IO Unit := do
  IO.println "case,n,width,history,old,physical,exact,worst_loss,allowance"
  let v := Experiments.HeaderThreshold.source
  let data : List Bytes := [Gap.short,List.replicate 8 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),v.take 37,v.take 38,v]
  for (xs,id) in data.zipIdx do
    for w in [2,4,8,16] do
      for cap in [2,3,131071] do
        let r : Joined.Request := ⟨xs,17,131071,w,cap⟩
        let old := Joint.Oracle.pareto (Gap.choices r r.solve)
        let now := (Wire.options Compact.boxes r).map (Wire.fee r)
        let mut exact := 0
        let mut worst := 0
        for p in now do
          let available := old.filter fun q => decide (q.2 ≤ p.2)
          let some oldMin := (available.map Prod.fst).min? | throw <| IO.userError "no cover"
          unless p.1 ≤ oldMin && oldMin ≤ p.1+Gap.penalty xs.length do
            throw <| IO.userError "guarantee"
          if oldMin == p.1 then exact := exact+1
          worst := max worst (oldMin-p.1)
        IO.println s!"{id},{xs.length},{w},{cap},{old.length},{now.length},{exact},{worst},{Gap.penalty xs.length}"
