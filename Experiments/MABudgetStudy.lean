import RCompress.Formats.Shared.Search.Trade.StorageSelection

namespace Experiments.MABudgetStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let sizes := [1,2,4,8,16,32]
  let js := sizes.zipIdx.map fun (k,i) =>
    Job.mk ⟨[UInt8.ofNat i],.moving (i%2 == 0),[]⟩ (consecutive k)
  let inputs := sizes.zipIdx.flatMap fun (k,i) =>
    List.replicate (k%5+1) [UInt8.ofNat i,65,66,67,68]
  let b : Bank := ⟨8,fun _ => [0,1,2,3]⟩
  let costs := model b.size 4 inputs
  let all := (List.range (3^6)).map fun v =>
    measure costs js fun j =>
      let i := (j.shape.lead.headD 0).toNat
      match v / 3^i % 3 with
      | 0 => .scan
      | 1 => .post
      | _ => .project
  IO.println "cap,buildWeight,queryWeight,feasible,setup,queries,bits,score"
  for cap in [0,99,100,174,175,250,400,543,544,545,800,1087,1088,1600,4096] do
    let legal := all.filter fun c => c.bits ≤ cap
    for (x,y) in [(1,0),(0,1),(1,1),(4,1),(1,8)] do
      let score := preference x y
      let c := measure costs js (adapt inputs cap score b 4 js)
      unless c.bits ≤ cap && (legal.map score).min? == some (score c) do
        throw <| IO.userError "budget"
      IO.println s!"{cap},{x},{y},{legal.length},{c.setup},{c.work},{c.bits},{score c}"

end Experiments.MABudgetStudy
