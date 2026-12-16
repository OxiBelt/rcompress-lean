import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.PriceAnswer

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,width,cap,prices,common_tokens,substitutions"
  let cases := [[],Floor.Ten.source,Fuse.Tie.source,Post.Gap.source,
    (List.range 15).map fun i => UInt8.ofNat ((i*i+i/7)%2)]
  for (v,id) in cases.zipIdx do
    for w in [2,4,8] do
      for cap in [2,8] do
        let q := Search.Wire.fresh ⟨v,17,3,w,cap⟩
        let x := Deferred.solve q
        let y := Reduce.solve q
        let a := x.map Solution.price
        let b := y.map Solution.price
        unless a.length == b.length && a.all b.contains && b.all a.contains &&
            y.all (fun z => Anchor.normal z.tokens &&
              Fuse.fee q z.tokens == (z.price.1/8,z.price.2)) do
          throw <| IO.userError "answer"
        let same := y.countP fun z => x.any fun t => t.price == z.price && t.tokens == z.tokens
        IO.println s!"{id},{w},{cap},{a.length},{same},{a.length-same}"
