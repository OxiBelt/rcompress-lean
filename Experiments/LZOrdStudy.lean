import RCompress.Formats.Shared.Search.Share.ProbeTariff

namespace Experiments.LZOrdStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let sizes := [1,2,4,8,16,32,64,128]
  let js := sizes.zipIdx.map fun (k,i) =>
    Job.mk ⟨[UInt8.ofNat i],.moving true,[33]⟩ (consecutive k)
  let targets := sizes.zipIdx.map fun (_,i) => [UInt8.ofNat i,97,98,99,100,33]
  let sets := [[],targets,targets++targets,List.replicate 16 [0,97,98,99,100,33],
    (List.replicate 8 targets).flatten,List.replicate 64 [7,65,66,67,68,33]]
  IO.println "population,workload,queries,bill,scan,post,project,scanClasses,postClasses,projectClasses"
  for w in [2,4,8,16,32,64,128,256] do
    let b : Bank := ⟨w,fun i => [UInt8.ofNat i,1,2,3]⟩
    for (xs,i) in sets.zipIdx do
      let model := prices {} w 4 xs
      let best := trained {} xs b 4 js
      let cost := quote model js best
      let a := quote model js (fun _ => .scan)
      let q := quote model js (fun _ => .post)
      let r := quote model js (fun _ => .project)
      let used := js.map best
      unless cost ≤ min a (min q r) do throw <| IO.userError "setup"
      IO.println s!"{w},{i},{xs.length},{cost},{a},{q},{r},{used.count .scan},{used.count .post},{used.count .project}"

end Experiments.LZOrdStudy
