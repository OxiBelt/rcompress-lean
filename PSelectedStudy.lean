import RCompress.Algorithms.Waves.FilteredTable

open RCompress LZ LZ.Wave Joint

namespace PSelectedStudy

def price (d : Nat) := d.log2

def bill : Bellman.Price
  | .lit _ => 8
  | .copy d n => price d + (7+n.log2)

theorem consistent : Spans.Consistent price bill :=
  fun _ _ _ le => Nat.add_le_add_right le _

def check (j : Work) (g : Tariff Bool Bool) (sel : Selector g j.restricted j.width j.cap) :
    IO (Nat × Nat) := do
  let raw := j.solve g
  let cut := j.usingSelector g sel
  unless raw.length == cut.length &&
      (cut.map Solution.price).all (raw.map Solution.price).contains &&
      (raw++cut).all (fun x => x.run j.width j.cap j.history == some j.source) do
    throw <| IO.userError "stateful"
  return (raw.length,cut.countP (fun x => !raw.contains x))

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let j : Work := ⟨⟨64,3,12⟩,[1,0,1,0],v,11,6,w,cap⟩
  let g := Flat.tariff bill 10
  let one := Test.flat bill 10
  let raw := j.solve g
  let full := j.usingSelector g (one.select j.restricted w j.cap)
  let quick := j.usingSelector g (Spans.select j.restricted w j.cap 10 bill price consistent)
  for cut in [full,quick] do
    unless cut.length == raw.length &&
        (raw.map Solution.price).all (cut.map Solution.price).contains do
      throw <| IO.userError "additive"
  for x in raw++full++quick do
    unless x.run j.width j.cap j.history == some j.source do throw <| IO.userError "replay"
  let state := StateExample.tariff
  let pred := Test.finite state [false,true] (fun s => by cases s <;> simp)
  let (points,ties) ← check j state (pred.select j.restricted w j.cap)
  let a := full.countP (fun x => !raw.contains x)
  let b := quick.countP (fun x => !raw.contains x)
  IO.println s!"{id},{w},{cap},{raw.length},{a},{b},{points},{ties}"

end PSelectedStudy

def main : IO Unit := do
  IO.println "case,width,cap,additive,token_changes,span_changes,stateful,state_changes"
  let data : List Bytes := [[],[0,1,1,0],[0,1,0,1,1,0,1],List.replicate 32 1,
    (List.range 40).map (fun i => UInt8.ofNat (i%3)),
    (List.range 60).map (fun i => UInt8.ofNat ((i*i+i/11)%2))]
  for (v,id) in data.zipIdx do
    for w in [1,4,7,12] do
      for c in [0,3,8,24] do PSelectedStudy.test v id w c
