import RCompress.Formats.Zstd.Reverse.MergeLiteral

open RCompress Zstd Zstd.Quotient Zstd.Seq Zstd.FSE Backward.Fuse

def main : IO Unit := do
  IO.println "last,state,min_net,ties,penalty_changes"
  for last in [true,false] do
    for s in [:if last then 1 else 4] do
      let mut bound := 20
      let mut ties := 0
      let mut changed := 0
      for i in [:litBands.length] do
        let a := atCell ll s 0
        let b := atCell ll a.1 i
        let c := atCell ll s i
        let paid := b.2+(if last then 0 else a.2)
        let used := (if last then 0 else c.2)+penalty c.1 b.1
        let delta := paid-used
        unless decide (Saves ll s i 0 i last 0 0 delta) &&
            !(decide (Saves ll s i 0 i last 0 0 (delta+1))) do
          throw <| IO.userError "literal gap"
        if delta < bound then
          bound := delta
          ties := 1
        else if delta == bound then ties := ties+1
        if used > (if last then 0 else c.2) then changed := changed+1
      IO.println s!"{last},{s},{bound},{ties},{changed}"
