import RCompress.Formats.Zstd.Joint.ContextSolver

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "length,width,history,requests,products,solutions,witness_changes"
  for n in [:8] do
    for w in [2,4,8] do
      for budget in [0,3,131071] do
        let mut runs := 0
        let mut answers := 0
        let mut changes := 0
        for k in [:2^n] do
          let v := (List.range n).map (fun i => UInt8.ofNat ((k/2^i)%2))
          let r : Joined.Request := ⟨v,7,131071,w,budget⟩
          let product := Stored.Product.all r
          let exact := Joint.Oracle.pareto product
          let xs := boxes.search r
          let prior := Stored.frontier (Compact.filtered r)
          let prices := xs.map view
          unless prices.length == exact.length && exact.all prices.contains &&
              xs.all (fun x => (body x.tokens).length == (view x).1 &&
                x.run w r.work.cap [] == some v) do throw <| IO.userError "objective"
          runs := runs+product.length
          answers := answers+xs.length
          changes := changes + xs.countP (fun x => !prior.contains x)
        IO.println s!"{n},{w},{budget},{2^n},{runs},{answers},{changes}"
