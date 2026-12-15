import RCompress.Algorithms.Waves.DirectTable

open RCompress LZ LZ.Wave Joint

namespace PTableStudy

def tariff : Tariff Bool Bool where
  initial := true
  offers t s := match t with
    | .lit _ => [⟨false,false,if s then 4 else 7⟩]
    | .copy d n => [⟨false,false,5+d⟩,⟨true,true,6+d+n/16⟩]
  finish s := some (if s then 3 else 2)

def test (id : Nat) (v : Bytes) (depth w : Nat) : IO Unit := do
  let h : Bytes := [0,1,0,1]
  let a := Graph.indexed ⟨64,3,12⟩ (h++v).toArray 32 depth
  let cap := 16
  let tab := build tariff a w cap v.length
  let rows := initial tariff a w cap h.length
  let got := search tariff a w cap h.length
  unless tab.size == v.length+1 && rows == fetch a.input.size tab h.length &&
      got.all (fun x => x.run w cap h == some v) do throw <| IO.userError "table"
  let mut oracle := 0
  if v.length ≤ 6 then
    let product := Oracle.raw tariff (paths a h.length) w cap
    let best := Oracle.pareto product
    unless best.length == got.length && best.all (got.map Solution.price).contains &&
        rows == solved tariff a w cap h.length do throw <| IO.userError "reference"
    oracle := product.length
  let sizes := tab.toList.map List.length
  IO.println s!"{id},{v.length},{depth},{w},{sizes.sum},{sizes.max?.getD 0},{got.length},{oracle}"

end PTableStudy

def main : IO Unit := do
  IO.println "case,length,depth,width,kept,peak,solutions,short_reference"
  let data : List Bytes := [[],[1],[1,0,1,0],[1,1,1,1,1],[0,1,0,1,0,1],
    List.replicate 48 1,(List.range 72).map (fun i => UInt8.ofNat (i%7)),
    (List.range 128).map (fun i => UInt8.ofNat ((i+i/19)%3))]
  for (v,id) in data.zipIdx do
    for depth in [0,2,5,12] do
      for w in [2,4,8] do PTableStudy.test id v depth w
