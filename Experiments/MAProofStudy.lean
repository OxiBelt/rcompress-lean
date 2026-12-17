import RCompress.Formats.Shared.Search.Trade.ExactPolicySet

namespace Experiments.MAProofStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "classes,assignments,attained,efficient,uniquePairs,gridBound"
  for n in [:8] do
    let js := (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],.moving (i%3 == 0),[]⟩ (consecutive (i+1))
    let tariffs : Tariffs := fun f =>
      ⟨if f == .moving false then ⟨5,0,123⟩ else ⟨9,0,155⟩,fun j m =>
        let k := j.rows.length
        match m with
        | .scan => ⟨0,k*5,0⟩
        | .post => ⟨4*k,5,25*(slots k)⟩
        | .project => ⟨0,k,0⟩⟩
    let bills := (List.range (3^n)).map fun q =>
      measure tariffs js fun j =>
        match q / 3^((j.shape.lead.headD 0).toNat) % 3 with
        | 0 => .scan
        | 1 => .post
        | _ => .project
    let unique := bills.eraseDups
    let exact := unique.filter fun a =>
      !(unique.any fun b => b != a && decide (b.Fits a))
    let found := (Trade.frontier tariffs js).map Point.bill
    let pairs := (found.map fun b => (b.setup,b.work)).eraseDups
    let hi := (found.map Trade.Bill.setup).max?.getD 0
    let cap := (found.map Trade.Bill.work).max?.getD 0
    unless pairs.length == found.length && found.length == exact.length &&
        exact.all found.contains && (hi+1)*(cap+1) ≥ pairs.length do
      throw <| IO.userError "grid"
    IO.println s!"{n},{bills.length},{unique.length},{exact.length},{pairs.length},{(hi+1)*(cap+1)}"

end Experiments.MAProofStudy
