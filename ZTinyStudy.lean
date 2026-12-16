import RCompress.Formats.Zstd.Joint.ResidualSolver

open RCompress LZ Wave Zstd Zstd.Joined Stored Stored.Compact

def main : IO Unit := do
  IO.println "case,n,width,parses,regular_labels,compact_labels,strict_rows,answers"
  let cases : List Bytes := [[],[1],[0,1,0,1,0,1],List.replicate 7 0,
    [0,1,0,1,0,0,1,0],List.replicate 9 1,List.replicate 10 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in cases.zipIdx do
    for w in [4,8] do
      let r := Joined.Request.full v 17 w
      let n := v.length
      let b := ref r
      let c := Compact.program r
      let ts := LZ.enumerate Group.limits [] v
      unless ts.all (fun path => b.cost path == c.cost path &&
          c.cost path / 8 == (body path).length) do throw <| IO.userError "prices"
      let before := Joint.build b.tariff r.work.restricted w r.work.cap n
      let after := Joint.build c.tariff r.work.restricted w r.work.cap n
      let mut old := 0
      let mut new := 0
      let mut fewer := 0
      for i in [:n+1] do
        let a := Joint.fetch n before i
        let d := Joint.fetch n after i
        old := old+a.length
        new := new+d.length
        if a.length > d.length then fewer := fewer+1
        unless d.all (fun x => x.code.state.prior == i) do throw <| IO.userError "position"
      let prices := (Stored.solve r).map view
      let ys := Compact.solve r
      unless prices.length == ys.length && ys.all (fun y =>
        prices.contains (view y) && y.run w r.work.cap [] == some v) do
        throw <| IO.userError "frontier"
      IO.println s!"{id},{n},{w},{ts.length},{old},{new},{fewer},{ys.length}"
