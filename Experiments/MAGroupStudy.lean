import RCompress.Formats.Shared.Search.Trade.FamilyAlternatives

namespace Experiments.MAGroupStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "classes,setup,actual,withOverpayment,extra,frontier,paid"
  for n in [:9] do
    let js := (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ (consecutive (2*i+1))
    for base in [0,3,32,128] do
      let t : Rate := ⟨⟨base,0,base*68⟩,fun j p =>
        let k := j.rows.length
        match p with
        | .scan => ⟨0,5*k,0⟩
        | .post => ⟨4*k,5,25*(1+3*k)⟩
        | .project => ⟨0,k,0⟩⟩
      let expr := Trade.family t js
      let all := (Trade.rows t true js).expand.map fun p =>
        if p.route.any (fun a => a.2 == .project) then t.opening.add p.bill else p.bill
      let points := expr.solve
      let mut activeCount := 0
      for p in points do
        let uses := p.route.any fun a => a.2 == .project
        if uses then activeCount := activeCount+1
        unless all.contains p.bill && all.all (fun c => !decide (c.Fits p.bill) || c == p.bill) do
          throw <| IO.userError "feasibility"
      unless all.all (fun c => points.any fun p => decide (p.bill.Fits c)) do
        throw <| IO.userError "cover"
      let full := expr.expand.length
      IO.println s!"{n},{base},{all.length},{full},{full-all.length},{points.length},{activeCount}"

end Experiments.MAGroupStudy
