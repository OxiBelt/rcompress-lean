import RCompress.Algorithms.Waves.DirectAssignments

open RCompress LZ LZ.Wave Joint

namespace PProjectStudy

def tariff : Tariff Nat Nat where
  initial := 0
  offers t s := match t with
    | .lit byte => [⟨(s+byte.toNat)%3,0,8-s⟩]
    | .copy d n => [⟨0,1,5+d⟩,⟨2,2,6+d+n%2⟩]
  finish s := some (s+3)

def test (id : Nat) (v : Bytes) (cap : Nat) : IO Unit := do
  let h := [65,66,65,66].map UInt8.ofNat
  let p : Limits := ⟨8,3,258⟩
  let ts := LZ.enumerate p h v
  let mut alternatives := 0
  let mut witnesses := 0
  let mut context := 0
  let mut prices := 0
  for w in [1,2,3,4,6] do
    let reference := Oracle.raw tariff ts w cap
    let expected := Oracle.pareto reference
    let all := pool tariff w cap ts
    let partials := (Row.order Nat Nat).prune all
    let best := projected tariff w cap ts
    let got := best.map Solution.price
    unless got.length == expected.length && expected.all got.contains do throw <| IO.userError "price"
    for x in best do
      unless x.run w cap h == some v && (x.tasks w cap).length == x.price.2 &&
          (tariff.close x.code) == some x.price.1 do throw <| IO.userError "witness"
    alternatives := alternatives+reference.length
    witnesses := witnesses+all.length
    context := context+partials.length
    prices := prices+got.length
  IO.println s!"{id},{cap},{ts.length},{alternatives},{witnesses},{context},{prices}"

end PProjectStudy

def main : IO Unit := do
  IO.println "case,cap,paths,raw_outcomes,code_witnesses,context_rows,frontier"
  let inputs : List String := ["","A","AB","AAAA","ABAB","BAAAA","ABABAB","AAAAAA"]
  for (s,id) in inputs.zipIdx do
    for c in [0,1,2,3,5,8] do PProjectStudy.test id s.toUTF8.data.toList c
