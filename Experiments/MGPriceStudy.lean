import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.MaskBudget

namespace Experiments.MGPriceStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let all := (List.range 21).flatMap fun k =>
    (List.range (population d.words.depths (k+4))).map (fun i => (k+4,i))
  let first := all.filter (fun r => r.2 < 4)
  let last := all.filter (fun r => r.2+4 ≥ population d.words.depths r.1)
  let bands := all.filter (fun r => r.2%63 == 0)
  let traces := [[],all,all++all,(List.replicate 8 first).flatten,
    (List.replicate 8 last).flatten,(List.replicate 16 bands).flatten,
    (List.replicate 256 [(4,0),(12,7),(19,19),(24,0)]).flatten]
  IO.println "trace,requests,limit,slots,hits,misses,snapshots,beatsZero"
  for limit in [0,1,2,4,8,16,20,32,64,128,256,512,1024,2048] do
    let p := Page.make .compact limit d
    for (qs,key) in traces.zipIdx do
      let b := Bank.measure p qs
      unless b == Bank.price d.words limit qs && (b.work < qs.length) == (b.slots < b.hits) do
        throw <| IO.userError "prediction"
      IO.println s!"{key},{qs.length},{limit},{b.slots},{b.hits},{b.misses},{b.work},{decide (b.work < qs.length)}"

end Experiments.MGPriceStudy
