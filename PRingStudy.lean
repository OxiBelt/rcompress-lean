import RCompress.Algorithms.Waves.SuffixRing

open RCompress LZ LZ.Wave Joint

namespace PRingStudy

def test (id : Nat) (v : Bytes) (limit : Nat) : IO Unit := do
  let g := StateExample.tariff
  let h : Bytes := [0,1,0,1,1,1]
  let a := Graph.indexed ⟨32,3,limit⟩ (h++v).toArray 12 5
  let n := v.length
  let slots := min (span a) n
  let mut labels := 0
  let mut solutions := 0
  let mut kept := 0
  for w in [2,4,7,16] do
    let tab := build g a w 16 n
    let store := Joint.Ring.store g a w 16 h.length slots
    let result := Joint.Ring.search g a w 16 h.length slots
    unless store.slots.size == slots && result == search g a w 16 h.length &&
        result.all (fun x => x.run w 16 h == some v) do throw <| IO.userError "cache"
    for d in [1:slots+1] do
      unless store.read [] d == fetch a.input.size tab (h.length+d) do
        throw <| IO.userError "retained row"
    labels := labels+(tab.toList.map List.length).sum
    kept := kept+(store.slots.toList.map List.length).sum
    solutions := solutions+result.length
  IO.println s!"{id},{n},{limit},{n+1},{slots},{labels},{kept},{solutions}"

end PRingStudy

def main : IO Unit := do
  IO.println "case,length,max_length,full_rows,slots,full_labels,ring_labels,solutions"
  let inputs : List Bytes := [[],[1],[0,1,1,0,0,1],List.replicate 33 1,
    (List.range 96).map (fun i => UInt8.ofNat (i%3)),
    (List.range 256).map (fun i => UInt8.ofNat ((i/4+i/7)%2))]
  for (v,id) in inputs.zipIdx do
    for k in [0,1,3,6,11,19] do PRingStudy.test id v k
