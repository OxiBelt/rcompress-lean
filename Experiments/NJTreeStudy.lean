import RCompress.Formats.Zstd.Catalogue.Allocation.FrequencyCache

namespace Experiments.NJTreeStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "keys,frames,pattern,requests,stored,linearVisits,counterUpdates"
  for n in [1,4,16,64,256] do
    let ids := (List.range n).map (fun i => i*65537)
    for m in [0,1,17,128,1024,4096] do
      for label in ["dense","hot","skips"] do
        let fs := (List.range m).map fun i =>
          let id := if label == "hot" && i%13 != 0 then 0 else (i%n)*65537
          if label == "skips" && i%5 != 0 then Frame.skip 0x184d2a50 []
          else Frame.standard ⟨131072,id,none,false⟩ [] none
        let counts := census fs
        let keys := requests fs
        let fromTree := ids.map (fun i => counts.getD i 0)
        unless fromTree == ids.map (fun i => keys.count i) && fromTree.sum == keys.length &&
            counts.size ≤ min keys.length n do throw <| IO.userError "frequency tree"
        IO.println s!"{n},{m},{label},{keys.length},{counts.size},{n*keys.length},{keys.length}"

end Experiments.NJTreeStudy
