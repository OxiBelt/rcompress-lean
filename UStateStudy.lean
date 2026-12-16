import RCompress.Formats.Zstd.Reverse.DeferredState

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "copies,uniform,records,closes,distinct_fees,min_bits,max_bits"
  for n in [0,1,2,3,4,5,8,9,12,16,32,128] do
    for u in [true,false] do
      let ts := (List.range n).flatMap fun i =>
        let d := 1+(i*3)%7
        if i%2 == 0 then [Token.lit 0,.copy d (4+i%78)] else [.copy d 5]
      let size := n*100
      let record := (engine u size initial).record ts
      let old := (Joined.Stored.Compact.tariff u size).cost ts
      let mut totals := []
      for a in [1:7] do
        for b in [1:7] do
          for c in [1,4,8] do
            let r : Repeats := ⟨a,b,c⟩
            let key := (engine u size r).record ts
            let total := record.bits + endFee r record.state
            unless key == record && total + explicitCost ts == old + Deferred.finish r 0 ts do
              throw <| IO.userError "settlement"
            totals := total::totals
      let min := totals.min?.getD 0
      let max := totals.max?.getD 0
      IO.println s!"{n},{u},1,{totals.length},{totals.eraseDups.length},{min},{max}"
