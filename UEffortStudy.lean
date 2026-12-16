import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredStudy

open RCompress LZ Wave Zstd Backward

def volume {σ τ : Type} [DecidableEq σ] (q : Search.Query) (g : Joint.Tariff σ τ) :
    Nat × Nat × Nat × Nat := Id.run do
  let w := q.task.width
  let cap := q.task.work.cap
  let n := q.task.source.length
  let a := q.task.work.restricted
  let tab := Joint.build g a w cap n
  let mut offered := 0
  let mut retained := 0
  let mut peak := 0
  let mut price := 0
  for i in [:n] do
    let rows := Joint.fetch n tab i
    let incoming := Joint.expand g a w cap i (Joint.fetch n tab)
    retained := retained+rows.length
    offered := offered+incoming.length
    peak := max peak rows.length
    price := price+incoming.length*(incoming.length-1)
  return (offered,retained,peak,price)

def main : IO Unit := do
  IO.println "case,width,offers_base,offers_new,rows_base,rows_new,peak_base,peak_new,bound_base,bound_new"
  let samples : List Bytes := [List.replicate 9 0,Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 15).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in samples.zipIdx do
    for w in [3,8] do
      let q := Search.Wire.fresh ⟨v,13,3,w,9⟩
      let (a,b,c,d) := volume q q.engine
      let (e,f,g,h) := volume q (Deferred.machine q).tariff
      IO.println s!"{id},{w},{a},{e},{b},{f},{c},{g},{d},{h}"
