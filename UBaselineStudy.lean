import RCompress.Formats.Zstd.Reverse.DeferredBaseline

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "length,history,records,legal_assignments,tight,deficit,maximum"
  for n in [0:5] do
    for (r,id) in [initial,⟨3,3,2⟩,⟨4,1,4⟩].zipIdx do
      let mut count := 0
      let mut tight := 0
      let mut deficit := 0
      let mut peak := 0
      let mut records := 0
      for i in [:6^n] do
        let ts := (List.range n).flatMap fun j =>
          let k := i/6^j%6
          let t := Token.copy (1+k/2) (3+(i+j)%5)
          if k%2 == 0 then [t] else [Token.lit 0,t]
        let qs := asks 0 ts
        let actual := assignments r qs
        let costs := actual.map fun z => Backward.price false (fill ts z.1)
        let value := Deferred.reference false r ts
        let best := costs.min?.getD 0
        unless best ≥ value && value == Deferred.bill false r ts &&
            value == Deferred.settle false r ts && (best == value) == Anchor.clean r qs do
          throw <| IO.userError "baseline"
        records := records+1
        count := count+costs.length
        if best == value then tight := tight+1
        deficit := deficit+best-value
        peak := max peak (best-value)
      IO.println s!"{n},{id},{records},{count},{tight},{deficit},{peak}"
