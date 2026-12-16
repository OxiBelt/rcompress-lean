import RCompress.Algorithms.Waves.ContextDominance

open RCompress LZ LZ.Wave Joint

namespace ZRuleStudy

def test (v : Bytes) (w : Nat) : IO Unit := do
  let a := Graph.indexed ⟨32,3,8⟩ v.toArray 11 4
  let g := StateExample.tariff
  let check := Test.finite g [false,true] (by intro b;cases b <;> simp)
  let sel := check.select a (w+1) 16
  let r := Relax.baseline g a (w+1) 16 (Nat.succ_pos _)
  let tab := Joint.build g a (w+1) 16 v.length
  let read := Joint.fetch v.length tab
  let mut tested := 0
  let mut rows := 0
  for i in [:v.length+1] do
    let a := r.next sel i read
    unless a == sel.step i read do throw <| IO.userError "implementation"
    let prices := (Joint.finish g a).map Solution.price
    let other := (Joint.finish g (read i)).map Solution.price
    unless prices.length == other.length && prices.all other.contains do
      throw <| IO.userError "coverage"
    tested := tested+1
    rows := rows+a.length
  IO.println s!"{v.length},{w+1},{tested},{rows}"

end ZRuleStudy

def main : IO Unit := do
  IO.println "length,width,positions,retained"
  for n in [0,1,4,8,12,24,32] do
    let v := (List.range n).map fun i => UInt8.ofNat ((i*i+i/3)%2)
    for w in [0,2,3,7] do ZRuleStudy.test v w
