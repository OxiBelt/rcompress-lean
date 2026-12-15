import RCompress.Algorithms.Waves.FixedTariff

open RCompress LZ LZ.Wave Joint

namespace PFlatStudy

def fixed : Bellman.Price
  | .lit b => 8 + b.toNat%2
  | .copy d n => 7 + d.log2 + n.log2

def test (id : Nat) (v : Bytes) (cap : Nat) : IO Unit := do
  let h : Bytes := [1,0,1,0]
  let p : Limits := ⟨12,3,16⟩
  let all := (LZ.enumerate p h v).filter (fun ts => Rebase.required ts ≤ cap)
  let mut count := 0
  let mut solved := 0
  let mut mixed := 0
  for w in [1,2,3,4,6,8] do
    let j : Work := ⟨p,h,v,5,cap,w,cap⟩
    let rows := j.solve (Flat.tariff fixed 10)
    let prices := rows.map Solution.price
    let reference := Oracle.pareto (all.map fun ts => (Bellman.sum fixed ts+10,
      (Direct.plan w (Shortcut.program cap ts)).length))
    unless !rows.isEmpty && reference.length == rows.length && reference.all prices.contains &&
        rows.all (fun x => x.price == Flat.pair fixed 10 w cap x.tokens &&
          x.code.tags.length == x.tokens.length && x.run w cap h == some v) do
      throw <| IO.userError "complete"
    count := count+all.length
    solved := solved+rows.length
    if rows.length > 1 then mixed := mixed+1
  IO.println s!"{id},{cap},{count},{solved},{mixed}"

end PFlatStudy

def main : IO Unit := do
  IO.println "case,cap,all_prices,efficient,multi_point_workloads"
  let data : List Bytes :=
    [[],[1],[0,1,0,1],[1,0,1,1,0,1,0],[0,1,0,1,0,1,0,1],
      List.replicate 8 1,List.replicate 9 0]
  for (v,id) in data.zipIdx do
    for cap in [0,1,2,3,4,6,12] do PFlatStudy.test id v cap
