import Checks.Common

namespace Checks
open RCompress LZ Zstd.BitPath

def staging : IO Unit := do
  let mut verified := 0
  let mut changes := 0
  for xs in Experiments.boundedWords 8 ++ [Experiments.PriceLoss.binary,Experiments.StageTie.bytes,
      Experiments.HeaderThreshold.source,List.replicate 34 0] do
    for (cap,depth,limit) in [(3,1,0),(16,16,6),(131072,131071,131071)] do
      let g := Zstd.Estimate.graph cap 4 depth xs
      let bank := cache g
      let direct := build g limit
      let stage := Stage.compute g limit
      verify "book size" (stage.book.size == xs.length)
      let a := Zstd.BitPath.parse g limit 0
      let b := Stage.result g limit
      if a != b then changes := changes+1
      verify "staged score" (score a == score b && LZ.decode g.limits [] b == some xs)
      for i in [:xs.length+1] do
        let old := (view direct i).map Entry.label
        let now := (view stage.rows i).map Entry.label
        verify "same labels" (old.length == now.length && old.all (fun x => now.contains x))
        if i < xs.length then
          let slots := stage.book[i]?.getD default
          verify "pending space" (slots.ending.length ≤ 1 && slots.earlier.length ≤ 3)
          verify "offer count" (proposed bank (view direct) i == proposed bank (view stage.rows) i)
          verify "work" (Stage.rowWork limit stage bank i ≤ 4*(g.limits.maxLength+limit+1))
        verified := verified+1
  verify "tie preservation boundary" (changes > 0)
  IO.println s!"compared {verified} staged entropy rows, {changes} different tied paths"

end Checks
