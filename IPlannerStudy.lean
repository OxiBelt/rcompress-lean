import RCompress.Formats.Zstd.Reverse.PricePlanner

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "n,width,requests,oracle_products,prices,blocks,compressed"
  for n in [:8] do
    for w in [2,4,8] do
      let mut alternatives := 0
      let mut count := 0
      let mut blocks := 0
      let mut coded := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let q := Search.Wire.fresh (Joined.Request.full v 7 w)
        let raw := Search.Product.raw q
        let target := Joint.Oracle.pareto raw
        let prices := (Reduce.select q).map (Fuse.fee q)
        let choices := Fuse.Wire.options Reduce.planner q
        unless prices.length == target.length && prices.all target.contains && target.all prices.contains &&
            !choices.isEmpty && choices.all (fun a => Fuse.Wire.replay q a == some v) do
          throw <| IO.userError "project"
        alternatives := alternatives+raw.length
        count := count+prices.length
        blocks := blocks+choices.length
        coded := coded+choices.countP Option.isSome
      IO.println s!"{n},{w},{2^n},{alternatives},{count},{blocks},{coded}"
