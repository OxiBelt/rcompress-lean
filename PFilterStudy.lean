import RCompress.Algorithms.Waves.MatchFilter

open RCompress LZ LZ.Wave Joint

namespace PFilterStudy

def flat : Bellman.Price
  | .lit _ => 8
  | .copy d n => 8+d.log2+n.log2

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let a := Graph.indexed ⟨64,3,12⟩ v.toArray 17 8
  let f := Test.flat flat 0
  let g := Test.finite StateExample.tariff [false,true] (fun b => by cases b <;> simp)
  let mut before := 0
  let mut one := 0
  let mut two := 0
  let mut merged := 0
  let mut changed := 0
  for i in [:v.length] do
    let raw := admitted a cap i
    let xs := (f.select a w cap).edges i
    let ys := (g.select a w cap).edges i
    unless xs.all raw.contains && ys.all raw.contains &&
        raw.all (fun t => xs.any (fun x => f.usable w cap x t)) &&
        raw.all (fun t => ys.any (fun y => g.usable w cap y t)) do
      throw <| IO.userError "substitution"
    before := before+raw.length
    one := one+xs.length
    two := two+ys.length
    if xs.length < raw.length then changed := changed+1
    if ys.length < raw.length then merged := merged+1
  IO.println s!"{id},{w},{cap},{before},{one},{two},{changed},{merged}"

end PFilterStudy

def main : IO Unit := do
  IO.println "case,width,cap,admitted,additive,stateful,additive_cuts,stateful_cuts"
  let inputs : List Bytes := [[],[0,1,0,1,0,1],List.replicate 40 1,
    (List.range 64).map (fun i => UInt8.ofNat (i%3)),
    (List.range 96).map (fun i => UInt8.ofNat ((i/8+i)%4))]
  for (v,id) in inputs.zipIdx do
    for w in [2,4,8,16] do
      for c in [2,4,8,16,64] do PFilterStudy.test v id w c
