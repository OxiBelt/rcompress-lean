import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergePlanner

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "case,width,cap,selected,changed_tags,changed_payload,changed_history"
  let data : List Bytes := [[],List.replicate 9 0,Floor.Ten.source,Post.Gap.source,
    (List.range 15).map fun i => UInt8.ofNat (i%4)]
  for (v,id) in data.zipIdx do
    for w in [2,4,8] do
      for cap in [2,8] do
        let q := Search.Wire.fresh ⟨v,13,3,w,cap⟩
        let previous := Search.baseline.solve q
        let new := (Fuse.recoverPlans Search.baseline).plans q
        let actual := new.map (Fuse.fee q)
        unless previous.map Search.view == actual && new.all Anchor.normal do
          throw <| IO.userError "recovery"
        let mut values := 0
        let mut wire := 0
        let mut states := 0
        for x in previous do
          let before := Search.offer noTracks q x
          let after := Fuse.offer noTracks x.tokens
          unless before.payload.length == after.payload.length do
            throw <| IO.userError "payload"
          if offsets (Search.spell x) != Anchor.values initial x.tokens then values := values+1
          if before.payload != after.payload then wire := wire+1
          if before.next.repeats != after.next.repeats then states := states+1
        IO.println s!"{id},{w},{cap},{previous.length},{values},{wire},{states}"
