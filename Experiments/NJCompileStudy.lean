import RCompress.Formats.Zstd.Catalogue.Allocation.CompiledLabels

namespace Experiments.NJCompileStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "sources,pool,frames,tableNodes,queries,mapped,default"
  for n in [0,1,2,3,8,16,32,64] do
    let ids := (List.range n).map (fun i => 65536+i*31)
    for m in [0,n/2,n,n+1,2*n+3] do
      let pool := (List.range m).map (fun i => i*(i+1))
      let fs := (List.range 97).map fun i =>
        let old := ids[(i*i+3)%n]?.getD 0
        Frame.standard ⟨131072,old,none,false⟩ [] none
      let t := prepare fs ids pool
      let route := cached t
      let reference := solve fs ids pool
      let queries := ids ++ [0,1,13,65535,2^31,2^32-1]
      let mut assigned := 0
      for i in queries do
        unless route i == reference i do throw <| IO.userError "lookup"
        if route i != i then assigned := assigned+1
      unless t.size == min n m do throw <| IO.userError "bank size"
      IO.println s!"{n},{m},{fs.length},{t.size},{queries.length},{assigned},{route 0}"

end Experiments.NJCompileStudy
