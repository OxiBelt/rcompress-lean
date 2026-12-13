import Checks.Common

namespace Checks
open RCompress LZ Deflate

def rangeMinima : IO Unit := do
  let mut count := 0
  for n in [0,1,2,7,31,63,258,517,775] do
    for b in [1,2,3,4,5,8,15,16,32,64,300] do
      let p : RMQ.Plan := ⟨max 1 b,by omega,258⟩
      let f := fun i => (i*113+17*i*i)%23
      let mut cache := RMQ.blank p
      for k in [:n+1] do
        let i := n-k
        cache := RMQ.push p cache i (f i)
        for j in [i,min n (i+1),min n (i+128),min n (i+258)] do
          if p.aligned j ∧ j+b ≤ n+1 then
            verify "cache" (cache.get p j == RMQ.best f j (b-1))
        let length := min (n+1-i) 258
        verify "exact reads" (p.reads i length + (b-1)*p.groups i length == length)
      verify "cache maintenance" (p.merges (n+1) == n+1-(n+1)/b && p.writes (n+1) == n/b+1)
  for xs in Experiments.boundedWords 8 do
    let t := Deflate.Reprice.indexed [1,0,1] xs 1 11
    let k := Deflate.Reprice.Range.fixed t (Graph.order limits _ 1 11)
    let orig := Bellman.build k.original
    for b in [0,1,2,3,4,8] do
      verify "identical suffix table" (k.fast b == orig)
      count := count+1
  let fees := RMQ.build Shortest.lengthCost 258
  let bounds := (List.range' 3 256).filter fun i => (RMQ.read fees i).more == 0
  verify "fixed runs" (bounds == [10,18,34,66,114,130,257,258])
  let policies : List Reprice.Policy := [.explore 8,.strict]
  for xs in [[],[0,1,1,1,1],List.replicate 1031 0,
      (List.range 1027).map (fun i => UInt8.ofNat (i%5)),
      (List.range 1028).map (fun i => UInt8.ofNat (i*i/17%11))] do
    let prior := Reprice.compress 19 12 policies [] xs
    for b in [0,2,4,5,8,32,258,259] do
      let y := Reprice.Range.compress 19 12 b policies [] xs
      verify "range dynamic" (y == prior && inflate xs.length y == some xs)
  IO.println s!"rolling suffix minima, {count} identical tables and trained blocks passed"

end Checks
