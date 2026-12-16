import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredMachine

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,n,depth,width,cap,solutions,normal,unique_prices,unchanged_with_shorter_ring"
  let inputs := [[],List.replicate 9 0,Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 16).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 18).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in inputs.zipIdx do
    for depth in [1,4] do
      for w in [3,8] do
        let q := Search.Wire.fresh ⟨v,19,depth,w,8⟩
        let m := Deferred.machine q
        let rows := Deferred.solve q
        let trimmed := q.task.work.measured m.tariff
        let valid := rows.countP fun x => Anchor.normal x.tokens
        let unique := (rows.map Deferred.view).eraseDups.length
        unless rows.length ≤ v.length+1 && rows == trimmed && rows.all (fun x =>
            x.run w q.task.work.cap [] == some v &&
            (m.tariff.all x.tokens).length == 1 && Deferred.view x == Fuse.fee q x.tokens) do
          throw <| IO.userError "ring"
        IO.println s!"{id},{v.length},{depth},{w},8,{rows.length},{valid},{unique},{rows == trimmed}"
