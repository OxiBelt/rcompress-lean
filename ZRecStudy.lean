import RCompress.Algorithms.Waves.ContextRing

open RCompress LZ LZ.Wave Joint

namespace ZRecStudy

def test (n depth k : Nat) : IO Unit := do
  let v := (List.range n).map fun i => UInt8.ofNat ((i*i+i/5)%2)
  let a := Graph.indexed ⟨64,3,12⟩ v.toArray 7 depth
  let g := StateExample.tariff
  let w := k+1
  let f := Test.finite g [false,true] (by intro b;cases b <;> simp)
  let sel := f.select a w 32
  let rule := Relax.baseline g a w 32 (Nat.succ_pos k)
  let slots := Joint.Ring.horizon a 0
  let direct := sel.build slots n
  let relaxed := rule.build sel slots n
  let gold := sel.search slots 0
  let actual := rule.search sel slots 0
  unless direct.slots == relaxed.slots && direct.cursor == relaxed.cursor && actual == gold &&
      actual.all (fun x => x.run w 32 [] == some v) do throw <| IO.userError "baseline"
  IO.println s!"{n},{depth},{w},{slots},{(relaxed.slots.toList.map List.length).sum},{actual.length}"

end ZRecStudy

def main : IO Unit := do
  IO.println "length,depth,width,slots,labels,solutions"
  for n in [0,1,3,7,15,32,65] do
    for depth in [0,1,4,8] do
      for k in [1,3,7] do ZRecStudy.test n depth k
