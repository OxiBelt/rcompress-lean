import RCompress.Formats.Zstd.Reverse.DeferredPrior

open RCompress Zstd Backward.Deferred

def main : IO Unit := do
  IO.println "alphabet,histories,one,two,distinct_triples,total_reset,total_reused"
  for n in [1:8] do
    let ds := List.range' 1 n
    let mut reused := 0
    let mut reset := 0
    for i in ds do
      for j in ds do
        for k in ds do
          let r : Repeats := ⟨i,j,k⟩
          for a in ds do
            unless (Prior.one a).enter (Zstd.move r a) == (Prior.one a).enter r do
              throw <| IO.userError "one"
            reused := reused+1
            for b in ds do
              if a == b then continue
              let p := Prior.two a b
              for d in ds do
                let result := p.enter (Zstd.move r d)
                if decide (p.has d) then
                  unless result == p.enter r do throw <| IO.userError "same"
                  reused := reused+1
                else
                  unless result == (⟨a,b,d⟩ : Repeats) do throw <| IO.userError "reset"
                  reset := reset+1
    IO.println s!"{n},{n^3},{n},{n*(n-1)},{n*(n-1)*(n-2)},{reset},{reused}"
