import RCompress.Formats.Zstd.Reverse.MergeMatch

open RCompress Zstd Zstd.Quotient Zstd.Seq Zstd.FSE Backward.Fuse

def main : IO Unit := do
  IO.println "last,state,feasible_triples,min_net,ties,x,y,sum"
  let bands := matchBands.zipIdx
  for last in [true,false] do
    for s in [:if last then 1 else 3] do
      let mut probes := 0
      let mut low := 100
      let mut witness := (0,0)
      let mut ties := 0
      for (x,i) in bands do
        for (y,j) in bands do
          unless checkRow (x,i) (y,j) do throw <| IO.userError "bound"
          let a := atCell ml s j
          let b := atCell ml a.1 i
          for (z,k) in bands do
            if x.base+y.base > z.last || x.last+y.last < z.base then continue
            let c := atCell ml s k
            let old := x.width+y.width+b.2+(if last then 0 else a.2)
            let new := z.width+(if last then 0 else c.2)+penalty c.1 b.1
            unless new < old do throw <| IO.userError "shift"
            let delta := old-new
            probes := probes+1
            if delta < low then
              let sum := max (x.base+y.base) z.base
              let first := max x.base (sum-y.last)
              low := delta
              witness := (first,sum-first)
              ties := 1
            else if delta == low then ties := ties+1
      let (x,y) := witness
      IO.println s!"{last},{s},{probes},{low},{ties},{x},{y},{x+y}"
