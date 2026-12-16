import RCompress.Formats.Zstd.Reverse.PriceTerminal

open RCompress Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "code,distances,regular,exceptions,min_delta,max_delta"
  for code in [2:18] do
    let mut seen := 0
    let mut yes := 0
    let mut low := 10
    let mut high := 0
    for d in [2^code-3:min 131072 (2^(code+1)-3)] do
      seen := seen+1
      if regular d then yes := yes+1
      let a := Deferred.Entry.start d false
      let b := Deferred.Entry.start d true
      for r in [(⟨d,1,2⟩ : Repeats),⟨d+1,d+2,d+3⟩] do
        let delta := a.pay r 1-b.pay r 1
        unless collectFive d false + (Deferred.Entry.start d (defer d false)).pay r 1 == a.pay r 1 do
          throw <| IO.userError "correction"
        low := min low delta
        high := max high delta
    IO.println s!"{code},{seen},{yes},{seen-yes},{low},{high}"
