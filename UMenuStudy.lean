import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.MergeBlocks

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,width,depth,blocks,raw_or_run,coded,smaller,issues"
  let data := [[],[3],List.replicate 8 0,Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 12).map fun i => UInt8.ofNat (i%3)]
  for (v,id) in data.zipIdx do
    for w in [2,3,4,8] do
      for depth in [1,8] do
        let q := Search.Wire.fresh ⟨v,11,depth,w,8⟩
        let new := Fuse.Wire.options Fuse.exhaustive q
        let prices := new.map (Fuse.Wire.cost q)
        let old := (Search.Wire.options Search.baseline q).map (Search.Wire.fee q)
        let plain := new.countP Option.isNone
        let bytes := (selectBlock true v).bytes.length
        unless prices.length == old.length && prices.all old.contains && old.all prices.contains &&
            !new.isEmpty && new.all (fun a => Fuse.Wire.replay q a == some v) do
          throw <| IO.userError "blocks"
        let smaller := prices.countP (fun p => p.1 < bytes)
        let issues := (prices.map Prod.snd).sum
        IO.println s!"{id},{w},{depth},{new.length},{plain},{new.length-plain},{smaller},{issues}"
