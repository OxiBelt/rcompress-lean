import RCompress.Formats.Shared.Search.Trade.LocalPolicies

namespace Experiments.MASelectStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let rates : Rate := ⟨⟨16,0,1088⟩,fun j p =>
    let k := j.rows.length
    match p with
    | .scan => ⟨0,k*16,0⟩
    | .post => ⟨4*k,16,25*(1+3*k)⟩
    | .project => ⟨0,k,0⟩⟩
  IO.println "classes,allowProject,product,retained,usesProjection"
  for n in [:9] do
    let js := (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ (consecutive (i+1))
    for allow in [false,true] do
      let expr := Trade.rows rates allow js
      let all := expr.expand
      let front := expr.solve
      let mut used := 0
      for p in all do
        unless p.route.map Prod.fst == js do throw <| IO.userError "order"
        let live := p.route.any fun (_,r) => r == .project
        if live then used := used+1
        unless (allow || !live) && front.any (fun q => decide (q.bill.Fits p.bill)) do
          throw <| IO.userError "dominance"
      unless all.length == (if allow then 3 else 2)^n do throw <| IO.userError "product"
      IO.println s!"{n},{allow},{all.length},{front.length},{used}"

end Experiments.MASelectStudy
