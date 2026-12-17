import RCompress.Formats.Shared.Search.Share.OpenOptimum

namespace Experiments.LZOptStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "classes,setup,gain,opened,minimum,greedy,candidateOwners"
  for n in [1,2,3,4,7,8,16,32,64] do
    let js := (List.range n).map fun i => Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ [(0,i)]
    for setup in [0,1,2,n-1,n,n+1,2*n] do
      let t : Tariff := ⟨setup,fun _ p => match p with
        | .scan => 7
        | .post => 9
        | .project => 6⟩
      let strategy := t.decideFamily js
      let cost := t.cost js strategy
      let greedy : Selection := fun _ => if 6+setup < 7 then .project else .scan
      let candidates := (List.range (n+1)).map fun k =>
        (n-k)*7 + k*6 + if k == 0 then 0 else setup
      let started := Share.active strategy js
      unless candidates.min? == some cost && started == decide (n > setup) &&
          cost+(n-setup) == 7*n do throw <| IO.userError "group"
      IO.println s!"{n},{setup},{t.gain js},{started},{cost},{t.cost js greedy},{candidates.count cost}"

end Experiments.LZOptStudy
