import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineCost

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,workload,width,inputs,eligible,slots,occupied,full_tests,bank_tests,scalar_tests,tree_tests,span"
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook].zipIdx do
    for w in [1,2,3,4,8,16,32,64,256,1024,8194,16385] do
      let workloads := [[],[1,2,3],List.range' 1 128,(List.range' 1 128).reverse,
        offsets.flatMap (fun t => [t.base,t.last]),Skyline.choices w]
      for (ds,k) in workloads.zipIdx do
        let q := Bank.build b.books w ds
        let xs := Bank.compact q
        let full := ds.filter (fun d => decide (Live b.books d))
        let charge := Network.bill 5 q.toList
        let pre := full.length-xs.length
        let slow := (Skyline.order b.books w).cost full
        unless charge.span == 13 && charge.work == 124+4*xs.length &&
            charge.work ≤ 232 do throw <| IO.userError "stages"
        IO.println s!"{id},{k},{w},{ds.length},{full.length},{q.size},{xs.length},{slow},{pre},{4*xs.length},{charge.work},{charge.span}"
