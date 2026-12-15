import RCompress.Algorithms.Waves.SpanCost

open RCompress LZ LZ.Wave Joint

namespace PSpanCostStudy

def key (d : Nat) := d.log2
def price : Bellman.Price
  | .lit _ => 8
  | .copy d n => 8+key d+n.log2

def test (v : Bytes) (id depth maxN : Nat) : IO Unit := do
  let a := Graph.indexed ⟨256,3,maxN⟩ v.toArray 17 depth
  let w := 8
  let cap := 32
  let g := Flat.tariff price 0
  let tab := build g a w cap v.length
  let mut early := 0
  let mut before := 0
  let mut after := 0
  let mut prior := 0
  let mut kept := 0
  for i in [:v.length] do
    let count := fun (ts : List Token) =>
      (ts.map fun t => (fetch v.length tab (i+t.size)).length).sum
    let all := admitted a cap i
    let cut := Spans.edges key a w cap i
    let ss := Spans.allowed a cap i
    let cost := (Spans.order key w cap).cost ss
    unless cut.length ≤ all.length && all.length ≤ 1+depth*maxN &&
        cost+ss.length ≤ depth*depth && count cut ≤ count all do
      throw <| IO.userError "bound"
    early := early+cost
    before := before+all.length
    after := after+cut.length
    prior := prior+count all
    kept := kept+count cut
  IO.println s!"{id},{depth},{maxN},{early},{before},{after},{prior},{kept},{decide (kept+early < prior)}"

end PSpanCostStudy

def main : IO Unit := do
  IO.println "case,depth,max_length,span_tests,raw_edges,pruned_edges,raw_extensions,pruned_extensions,fewer_at_parity"
  let data : List Bytes := [(List.range 64).map UInt8.ofNat,List.replicate 64 1,
    (List.range 64).map (fun i => UInt8.ofNat (i%7)),
    (List.range 64).map (fun i => UInt8.ofNat ((i/11+i)%3))]
  for (v,id) in data.zipIdx do
    for depth in [1,2,4,8] do
      for limit in [3,6,12,24] do PSpanCostStudy.test v id depth limit
