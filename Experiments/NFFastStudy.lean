import RCompress.Algorithms.Checkpoint.SparseDiscovery

namespace Experiments.NFFastStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,literalLead,groups,skipped,ordinaryScans,reachScans,selectedScans,selectedInserts"
  for w in [8,16,64,128,512] do
    for front in [0,1,4,8,16,32,128,512] do
      let mut cases := 0
      let mut skipped := 0
      let mut ordinary := 0
      let mut prior := 0
      let mut selected := 0
      let mut inserts := 0
      for d in ([1,2,w/4,w/2,w-1,w] : List Nat).eraseDups do
        for m in [1,3,7,16,64] do
          let ts := List.replicate front (Token.lit 44) ++ List.replicate 3 (Token.copy d m)
          let b := Credit.bill ts
          for r in [0,w/4,w/2,w-1,w] do
            let k := live w r ts
            let js := outside b ts k
            let ops := charge b ts k
            unless js == (Credit.indices ts).filter (k ≤ ·) &&
                (ops.1 == 0) == decide (b.seed ≤ k) && ops.2 == (visits k ts).length do
              throw <| IO.userError "discovery"
            cases := cases+1
            if ops.1 == 0 then skipped := skipped+1
            ordinary := ordinary+(Credit.effort w ts 0).1
            prior := prior+(Credit.effort b.reach ts k).1
            selected := selected+ops.1
            inserts := inserts+ops.2
      IO.println s!"{w},{front},{cases},{skipped},{ordinary},{prior},{selected},{inserts}"

end Experiments.NFFastStudy
