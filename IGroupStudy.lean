import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.PriceSelection

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,n,width,depth,cutoff,prices,identical_actions,compressed,smallest"
  let samples := [Floor.Ten.source,Fuse.Tie.source,Post.Gap.source,List.replicate 11 0,
    (List.range 16).map (fun i => UInt8.ofNat (i%4)),
    (List.range 18).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in samples.zipIdx do
    for w in [3,8] do
      let r : Joined.Request := ⟨v,17,3,w,12⟩
      let q := Search.Wire.fresh r
      let first := Route.options Route.combined 16 r
      let prices := first.map (Fuse.Wire.framed r)
      for cut in [0,16,64] do
        let next := Fuse.Wire.options (Reduce.grouped cut) q
        let cost := next.map (Fuse.Wire.framed r)
        unless prices.length == cost.length && cost.all prices.contains && prices.all cost.contains &&
            !next.isEmpty do throw <| IO.userError "price"
        for x in Reduce.planned cut q do
          let key := x.code.state.key
          let n := Reduce.address 12 key
          unless n < 2^54 && key == Reduce.read 12 n do throw <| IO.userError "address"
        let same := next.countP first.contains
        let coded := next.countP Option.isSome
        let best := (cost.map Prod.fst).min?.getD 0
        IO.println s!"{id},{v.length},{w},3,{cut},{cost.length},{same},{coded},{best}"
