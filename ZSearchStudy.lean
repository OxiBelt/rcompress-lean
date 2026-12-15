import RCompress.Formats.Zstd.Joint.BitSearch

open RCompress LZ LZ.Wave Zstd Zstd.Joined

namespace ZSearchStudy

def test (v : Bytes) (id w : Nat) : IO Unit := do
  let r := Joined.Request.full v 17 w
  let selected := r.solve
  let exact := BitPath.score ((BitPath.full 17).tokens v)
  let prices := selected.map Joint.Solution.price
  let all := LZ.enumerate Group.limits [] v
  let reference := Joint.Oracle.pareto (all.map fun ts =>
    (BitPath.score ts,(Direct.plan w (Shortcut.program r.work.cap ts)).length))
  unless prices.length == reference.length && reference.all prices.contains &&
      (prices.map Prod.fst).min? == some exact do throw <| IO.userError "objective"
  let mut raw := 0
  if v.length ≤ 6 then
    let product := Joint.Oracle.raw Joined.machine.tariff all w r.work.cap
    let verified := Joint.Oracle.pareto product
    unless verified.length == prices.length && verified.all prices.contains do
      throw <| IO.userError "product"
    raw := product.length
  for x in selected do
    unless x.run w r.work.cap [] == some v && x.price == r.charge x.tokens do
      throw <| IO.userError "replay"
  let best := ((prices.map Prod.snd).min?).getD 0
  IO.println s!"{id},{w},{v.length},{all.length},{raw},{prices.length},{exact},{best}"

end ZSearchStudy

def main : IO Unit := do
  IO.println "case,width,length,parses,short_product,prices,minimum_bits,minimum_issues"
  let data : List Bytes := [[],[1],[0,1,0,1,0,1],[0,0,0,0,0,0],[0,1,0,1,0,0,1,0],
    List.replicate 10 7,List.replicate 11 1,(List.range 14).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in data.zipIdx do
    for w in [1,2,3,4,5,8,16] do ZSearchStudy.test v id w
