import RCompress.Formats.Zstd.Joint.BitTariff
import RCompress.Algorithms.Waves.GroupedRing

open RCompress LZ Wave Wave.Joint Zstd

def tariff : Machine Nat where
  empty := 0
  next t n := match t with
    | .lit b => (n+1+b.toNat,1)
    | .copy d k => ((n+k+d)%17,3)
  close s := s%8

def main : IO Unit := do
  IO.println "n,width,index_depth,slots,states,priced,cutoffs"
  for n in [0,1,4,8,12,16,20] do
    let v := (List.range n).map fun i => UInt8.ofNat (i%3)
    for w in [3,8] do
      for d in [0,2,5] do
        let j : Work := ⟨⟨64,3,7⟩,[],v,11,d,w,8⟩
        let slots := Joint.Ring.horizon j.restricted 0
        let ref := j.solve tariff.tariff
        let base := Joint.Ring.initial tariff.tariff j.restricted w j.cap 0 slots
        for cut in [0,12,512] do
          let key := fun (i : Nat) => UInt64.ofNat (i%7)
          let xs := Grouped.root key cut tariff.tariff j.restricted w j.cap 0 slots
          unless xs == base && Grouped.plan key cut tariff.tariff j == ref do
            throw <| IO.userError "wrap"
        IO.println s!"{n},{w},{d},{slots},{base.length},{ref.length},3"
