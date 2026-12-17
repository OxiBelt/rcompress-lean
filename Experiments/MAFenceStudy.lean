import RCompress.Formats.Shared.Search.Trade.FrontierReduction

namespace Experiments.MAFenceStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let words : Bank := ⟨4,fun i => List.replicate 4 (UInt8.ofNat (65+i))⟩
  let classes := [1,1,1,2,3,4].zipIdx.map fun (k,i) =>
    Job.mk ⟨[UInt8.ofNat i],.moving (k == 1),[]⟩ (consecutive k)
  let targets := (List.range 6).map fun i => [UInt8.ofNat i,65,65,65,65]
  IO.println "volume,cap,construction,queries,points,price,retained"
  for k in [0,1,2,8,16] do
    let xs := Pricing.batches targets k
    let ts := model words.size 4 xs
    let full := Trade.frontier ts classes
    let small := curve words.size 4 xs classes
    for cap in [0,100,175,250,271,272,273,400,544,1088,4096] do
      for (setup,work) in [(0,1),(1,1),(1,0),(16,1)] do
        let s := preference setup work
        let cost := measure ts classes (Trade.select xs cap s words 4 classes)
        let other := measure ts classes (adapt xs cap s words 4 classes)
        unless cost.bits ≤ cap && s cost == s other && full.length == small.length &&
            (small.map Point.bill).contains cost do throw <| IO.userError "assignment"
        IO.println s!"{k},{cap},{setup},{work},{small.length},{s cost},{cost.bits}"

end Experiments.MAFenceStudy
