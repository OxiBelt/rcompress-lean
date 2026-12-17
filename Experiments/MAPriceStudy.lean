import RCompress.Formats.Shared.Search.Trade.CostLanguage

namespace Experiments.MAPriceStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let price : Tariffs := fun _ =>
    ⟨⟨32,0,2176⟩,fun _ p => match p with
      | .scan => ⟨0,128,0⟩
      | .post => ⟨16,32,325⟩
      | .project => ⟨0,4,0⟩⟩
  IO.println "classes,users,setup,work,reservation,missedSetup,overpaidSetup"
  for n in [1,2,3,8,32,64] do
    let js := (List.range n).map fun i => Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ (consecutive 4)
    for k in [:n+1] do
      let choose := fun j : Job =>
        if (j.shape.lead.headD 0).toNat < k then Share.Path.project else .post
      let c := measure price js choose
      let fixed := if k == 0 then 0 else 32
      unless c == Trade.Bill.mk (fixed+16*(n-k)) (k*4+32*(n-k))
          (68*fixed+325*(n-k)) do throw <| IO.userError "fixed fee"
      IO.println s!"{n},{k},{c.setup},{c.work},{c.bits},{fixed},{32*k-fixed}"

end Experiments.MAPriceStudy
