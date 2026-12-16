import RCompress.Formats.Zstd.Reverse.DeferredAdmission

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "n,width,sources,products,unique,efficient,branching,deferred"
  for n in [:8] do
    for w in [2,4,8] do
      let mut total := 0
      let mut seen := 0
      let mut kept := 0
      let mut normal := 0
      let mut previous := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let q := Search.Wire.fresh (Joined.Request.full v 11 w)
        let raw := Search.Product.raw q
        let actual := Joint.Oracle.pareto raw
        let old := (Search.baseline.solve q).map Search.view
        let rows := Deferred.chosen q
        let new := rows.map Deferred.view
        unless new.length == actual.length && old.length == actual.length &&
            actual.all (fun p => new.contains p && old.contains p) &&
            rows.all (fun x => x.run w q.task.work.cap [] == some v &&
              (Fuse.emit initial x.tokens).length == (Deferred.view x).1) do
          throw <| IO.userError "product"
        total := total+raw.length
        seen := seen+raw.eraseDups.length
        kept := kept+actual.length
        previous := previous+old.length
        normal := normal+new.length
      IO.println s!"{n},{w},{2^n},{total},{seen},{kept},{previous},{normal}"
