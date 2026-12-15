import RCompress.Algorithms.Waves.DirectSearch

open RCompress LZ LZ.Wave Joint

namespace PAPIStudy

def test (id : Nat) (v : Bytes) (w cap : Nat) : IO Unit := do
  let p : Limits := ⟨8,3,258⟩
  let h : Bytes := [0,1,1,0]
  let g := StateExample.tariff
  let full : Work := ⟨p,h,v,7,min cap p.window,w,cap⟩
  let shallow := {full with depth := 1}
  let results := full.solve g
  let prices := results.map Solution.price
  unless results == full.measured g &&
      results.all (fun x => x.run w full.cap h == some v &&
        Rebase.demand (Shortcut.program full.cap x.tokens) ≤ full.cap) do
    throw <| IO.userError "implementation"
  let approximate := (shallow.solve g).map Solution.price
  let mut lost := 0
  for x in prices do
    if !approximate.contains x then lost := lost+1
  unless approximate.all (fun x => prices.any fun p => decide (Under p x)) do
    throw <| IO.userError "monotonicity"
  let mut raw := 0
  if v.length ≤ 5 then
    let all := Oracle.raw g (LZ.enumerate p h v) w full.cap
    let expected := Oracle.pareto all
    unless expected.length == prices.length && expected.all prices.contains do
      throw <| IO.userError "all parses"
    raw := all.length
  IO.println s!"{id},{w},{cap},{prices.length},{approximate.length},{lost},{raw}"

end PAPIStudy

def main : IO Unit := do
  IO.println "case,width,allowance,global_points,shallow_points,missed,short_product"
  let values : List Bytes := [[],[1,1],[0,1,1,0],[1,0,1,1,0],[1,1,1,1,1],
    List.replicate 14 1,[0,1,1,0,0,1,1,0,1,1,0,0,1,1],
    (List.range 45).map (fun i => UInt8.ofNat ((i/5+i)%2))]
  for (v,id) in values.zipIdx do
    for w in [1,2,4,7] do
      for cap in [0,1,2,3,5,8,32] do PAPIStudy.test id v w cap
