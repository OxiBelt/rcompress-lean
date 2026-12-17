import RCompress.Formats.Shared.Search.Trade.PolicyExpression

namespace Experiments.MATreeStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let unit := Trade.Space.leaf ⟨Trade.Bill.zero,[]⟩
  IO.println "classes,full,efficient,covered,distinct"
  for n in [:9] do
    let expr := (List.range n).foldr (fun i t =>
      let j := Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ [(0,i)]
      let choose := fun c p => Trade.Space.leaf ⟨c,[(j,p)]⟩
      let step := Trade.Space.either (choose ⟨0,16+i,0⟩ .scan)
        (.either (choose ⟨4,2+i%3,25⟩ .post) (choose ⟨8,1,12+i⟩ .project))
      step.series t) unit
    let all := expr.expand
    let front := expr.solve
    let costs := front.map Point.bill
    for row in front do
      unless row.route.length == n && all.contains row &&
          all.all (fun x => !decide (x.bill.Fits row.bill) || x.bill == row.bill) do
        throw <| IO.userError "point"
    unless all.all (fun x => costs.any fun y => decide (y.Fits x.bill)) &&
        costs.eraseDups.length == front.length && all.length == 3^n do
      throw <| IO.userError "coverage"
    IO.println s!"{n},{all.length},{front.length},true,{costs.eraseDups.length}"

end Experiments.MATreeStudy
