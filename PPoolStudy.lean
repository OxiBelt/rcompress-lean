import RCompress.Algorithms.Waves.LabelExpansion

open RCompress LZ LZ.Wave Joint

namespace PPoolStudy

def test (id : Nat) (v : Bytes) (depth w : Nat) : IO Unit := do
  let h := [0,1,0,1].map UInt8.ofNat
  let p : Limits := ⟨12,3,9⟩
  let a := Graph.indexed p (h++v).toArray 7 depth
  let cap := 6
  let g := StateExample.tariff
  let order := Row.order Bool Bool
  let full := (List.range (a.input.size+1)).map fun i => pool g w cap (paths a i)
  let compact := full.map order.prune
  let get := fun j => compact[j]?.getD []
  let mut raw := 0
  let mut generated := 0
  let mut bound := 0
  let mut smaller := 0
  for i in [h.length:a.input.size] do
    let all := full[i]?.getD []
    let got := Joint.expand g a w cap i get
    let width := ((compact.drop (i+1)).map List.length).max?.getD 0
    let high := (a.edges i).length*width*2
    unless got.length ≤ high && got.all all.contains &&
        all.all (fun x => got.any (fun y => order.test y x)) do
      throw <| IO.userError "coverage"
    raw := raw+all.length
    generated := generated+got.length
    bound := bound+high
    if got.length < all.length then smaller := smaller+1
  IO.println s!"{id},{depth},{w},{raw},{generated},{bound},{smaller}"

end PPoolStudy

def main : IO Unit := do
  IO.println "case,depth,width,all_labels,proposals,bound,strict_positions"
  let inputs : List Bytes :=
    [[0],[1,1,1,1],[0,1,0,1,0,1],[0,0,1,1,0,0,1],List.replicate 7 1]
  for (v,id) in inputs.zipIdx do
    for depth in [0,1,3,12] do
      for w in [2,4,8] do PPoolStudy.test id v depth w
