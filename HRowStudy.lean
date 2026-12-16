import RCompress.Formats.Zstd.Joint.BitTariff
import RCompress.Algorithms.Waves.GroupedStep

open RCompress LZ Wave Wave.Joint

def simple : Machine Nat where
  empty := 0
  next t n := match t with
    | .lit b => ((n+b.toNat+1)%31,8)
    | .copy d k => ((3*n+k+d)%31,10+d.log2)
  close s := s%3

def main : IO Unit := do
  IO.println "n,buckets,cutoff,positions,stored,peak"
  for n in [0,1,4,8,12,16,20] do
    let data := (List.range n).map fun i => UInt8.ofNat (i%3)
    let g := Graph.indexed ⟨64,3,64⟩ data.toArray 9 6
    let ref := Joint.build simple.tariff g 8 12 n
    let lengths := ref.toList.map List.length
    for m in [1,3,31] do
      for cut in [0,10,200] do
        let current := Grouped.table (fun x => UInt64.ofNat (x%m)) cut simple.tariff g 8 12 n
        unless current == ref do throw <| IO.userError "table"
        IO.println s!"{n},{m},{cut},{current.size},{lengths.sum},{lengths.max?.getD 0}"
