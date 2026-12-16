import RCompress.Formats.Zstd.Joint.PendingOrder

open RCompress LZ LZ.Wave Joint Zstd Zstd.Joined

namespace ZOrderStudy

def test (v : Bytes) (id w : Nat) : IO Unit := do
  let a := Graph.indexed Group.limits v.toArray 9 4
  let cap := 16
  let g := Joined.machine.tariff
  let tab := Joint.build g a w cap v.length
  let mut before := 0
  let mut after := 0
  let mut smaller := 0
  let mut transferred := 0
  for i in [:v.length+1] do
    let raw := Joint.fetch v.length tab i
    let ord := Pending.order i
    let kept := ord.prune raw
    for x in raw do
      unless kept.any (fun y => ord.test y x) do throw <| IO.userError "coverage"
      for y in kept do
        if !ord.test y x then continue
        for p in [:i+1] do
          let one := BitPath.key p x.tokens
          let two := BitPath.key p y.tokens
          unless decide (two.le one) do throw <| IO.userError "prices"
          transferred := transferred+1
    before := before+raw.length
    after := after+kept.length
    if raw.length > kept.length then smaller := smaller+1
  IO.println s!"{id},{v.length},{w},{before},{after},{smaller},{transferred}"

end ZOrderStudy

def main : IO Unit := do
  IO.println "case,length,width,same_state,pruned_rows,strict_positions,prices_checked"
  let data : List Bytes := [[],List.replicate 8 0,List.replicate 11 1,
    (List.range 13).map (fun i => UInt8.ofNat (i%2)),
    (List.range 19).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for w in [2,4,8] do ZOrderStudy.test v id w
