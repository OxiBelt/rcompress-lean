import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeOracle

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,history,depth,width,normal,prices,compressed_bytes,issues"
  let examples : List Bytes := [[],List.replicate 8 0,Floor.Ten.source,Post.Gap.source,
    (List.range 12).map fun i => UInt8.ofNat (i%3)]
  for (v,id) in examples.zipIdx do
    for (r,k) in [initial,⟨4,1,4⟩].zipIdx do
      for w in [3,8] do
        for depth in [0,1,8] do
          let q : Search.Query := ⟨⟨v,7,depth,w,8⟩,r⟩
          let rows := Fuse.oracle q
          let prices := rows.map (Fuse.fee q)
          let ref := (Search.baseline.solve q).map Search.view
          unless prices.length == ref.length && prices.all ref.contains && ref.all prices.contains &&
              !rows.isEmpty do throw <| IO.userError "oracle"
          for ts in rows do
            let body := Fuse.emit r ts
            unless body.length == (Fuse.fee q ts).1 && Fuse.direct q ts == some v do
              throw <| IO.userError "result"
          let n := (Fuse.admissible q).length
          let bytes := (prices.map Prod.fst).sum
          let cost := (prices.map Prod.snd).sum
          IO.println s!"{id},{k},{depth},{w},{n},{rows.length},{bytes},{cost}"
