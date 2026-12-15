import RCompress.Algorithms.Waves.GraphHorizon

open RCompress LZ LZ.Wave Joint

namespace PHorizonStudy

def test (v : Bytes) (id depth : Nat) : IO Unit := do
  let h : Bytes := [0,1,0,1]
  let a := Graph.indexed ⟨256,3,258⟩ (h++v).toArray 127 depth
  let start := h.length
  let amount := Joint.Ring.horizon a start
  let mut visits := 0
  let mut cells := 0
  let mut edges := 0
  let mut longest := 0
  for i in [start:a.input.size] do
    visits := visits+(a.visits i).length
    cells := cells+(a.candidates i).length
    for t in a.edges i do
      edges := edges+1
      longest := max longest t.size
  let g := StateExample.tariff
  let plain := min (span a) v.length
  unless amount == longest && amount ≤ plain do throw <| IO.userError "bound"
  let gold := search g a 8 64 start
  let got := Joint.Ring.search g a 8 64 start amount
  unless got == gold do throw <| IO.userError "answer"
  let bad := amount > 0 && Joint.Ring.search g a 8 64 start (amount-1) != gold
  IO.println s!"{id},{depth},{v.length},{visits},{cells},{edges},{plain},{amount},{bad}"

end PHorizonStudy

def main : IO Unit := do
  IO.println "case,depth,length,visits,spans,edges,default,actual,smaller_loses"
  let samples : List Bytes :=
    [[],[0,1,0,1],[1,1,1,1,1,1,1,1],
     (List.range 64).map (fun n => UInt8.ofNat (n%7)),
     (List.range 128).map UInt8.ofNat,
     (List.range 96).map (fun n => UInt8.ofNat ((n*n+n/7)%15)),
     (List.range 96).map (fun n => UInt8.ofNat ((n+n/11)%4))]
  for (v,id) in samples.zipIdx do
    for depth in [0,1,3,6,12] do PHorizonStudy.test v id depth
