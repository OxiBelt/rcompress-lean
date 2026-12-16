import RCompress.Formats.Zstd.Reverse.DeferredEntry

open RCompress Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "prior,positive,last,probes,literal_changes,min_fee,max_fee"
  for p in [Prior.zero,.one 3,.two 3 1] do
    for pos in [false,true] do
      for last in [false,true] do
        let mut count := 0
        let mut changes := 0
        let mut low := 100
        let mut high := 0
        for a in [1:6] do
          for b in [1:6] do
            for c in [1:6] do
              let r : Repeats := ⟨a,b,c⟩
              for d in [1,2,3,4,5,61,256,8191,131071] do
                let x : Deferred.Entry := ⟨p,d,pos,last⟩
                if !(decide x.Valid) then continue
                let u := x.pay r 0
                let v := x.pay r 1
                unless v == x.pay r 131071 && (p == Prior.zero || u == v) do
                  throw <| IO.userError "leading"
                count := count+1
                if u != v then changes := changes+1
                low := min low (min u v)
                high := max high (max u v)
        IO.println s!"{p.level},{pos},{last},{count},{changes},{low},{high}"
