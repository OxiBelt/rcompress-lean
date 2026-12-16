import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeGrammar

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,slots,depth,cap,admitted,changed,distinct_outputs,fixed_points"
  let data : List Bytes := [List.replicate 9 0,Floor.Ten.source,Post.Gap.source,
    (List.range 12).map fun i => UInt8.ofNat (i%3)]
  for (v,id) in data.zipIdx do
    for slots in [1,7] do
      for depth in [0,1,2,5,8] do
        for cap in [2,8] do
          let r : Joined.Request := ⟨v,slots,depth,8,cap⟩
          let g := r.work.restricted
          let all := Joint.paths g 0
          let targets := all.map Fuse.fold
          let stable := all.filter Anchor.normal
          unless targets.all (fun ts => Joint.routed g 0 ts && stable.contains ts) &&
              stable.all targets.contains do throw <| IO.userError "closed"
          let changed := all.length-stable.length
          IO.println s!"{id},{slots},{depth},{cap},{all.length},{changed},{targets.eraseDups.length},{stable.length}"
