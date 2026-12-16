import RCompress.Formats.Zstd.Joint.ResidualTransition

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "meter,horizon,scenarios,replaced_counts,initial_fee,added,final_fee"
  for (k,id) in ([.raw,.constant,.sequences] : List Kind).zipIdx do
    for h in [0,1,8,31,32,128,4096,32512,131072] do
      let mut changed := 0
      let mut trials := 0
      let mut start := 0
      let mut extra := 0
      let mut total := 0
      for x in [:k.shape.stop+1] do
        let a := k.code h x
        if k.witness a != x then changed := changed+1
        let plans := [[(h,0)],[(0,h/2),(h/3,h/8),(h/8,0)],
          [(min 1 h,h-1),(0,0)]]
        for ds in plans do
          let d := (ds.map Prod.fst).sum
          let due := k.meter.pay x
          let (last,fee) := k.process a due ds
          unless last == k.code 0 (x+d) && fee == k.meter.pay (x+d) do
            throw <| IO.userError "transition"
          trials := trials+1
          start := start+due
          extra := extra+(fee-due)
          total := total+fee
      IO.println s!"{id},{h},{trials},{changed},{start},{extra},{total}"
