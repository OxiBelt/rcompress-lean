import Checks.Common

namespace Checks
open RCompress LZ Deflate

def demand : IO Unit := do
  let mut requests := 0
  for n in [38,259,1031] do
    for member : w in [1,2,3,4,5,8,16,32] do
      let p := RMQ.Plan.mk w (by
        have hw : w ∈ [1,2,3,4,5,8,16,32] := member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw;omega) 258
      let f := fun j => (n-j+j*j)%31
      let mut bank := RMQ.clear p n
      let mut seen := Array.replicate (n+1) false
      for k in [:n] do
        let i := n-k
        for target in [i,i+23,i+251,i+127,i+3] do
          let j := target + p.skip target
          if j ≤ i+258 && j+w ≤ n+1 then
            verify "one-sided check" (decide (RMQ.found p bank j) == seen[j]!)
            let (next,h) := RMQ.fetch p bank f j
            bank := next
            verify "absolute minimum" (h == RMQ.best f j (w-1))
            seen := seen.setIfInBounds j true
            requests := requests+1
  let mut count := 0
  for xs in Experiments.boundedWords 8 do
    let t := Reprice.indexed [1,0,1] xs 1 11
    let k := Reprice.Range.fixed t (Graph.order limits _ 1 11)
    let orig := Bellman.build k.original
    for b in [0,1,2,3,4,8] do
      verify "demand suffix table" (k.demand b == orig)
      count := count+1
  let policies : List Reprice.Policy := [.explore 8,.strict]
  for xs in [[],List.replicate 1024 1,
      (List.range 1220).map (fun i => UInt8.ofNat ((i*i/251)%251))] do
    let wire := Reprice.compress 17 16 policies [] xs
    for b in [0,1,2,3,4,5,8,16,32,64,258,259] do
      let y := Reprice.Range.compress 17 16 b policies [] xs .demand
      verify "demand wire" (wire == y && inflate xs.length y == some xs)
  IO.println s!"on-demand minima, {requests} hit checks, {count} suffix tables and complete bytes passed"

end Checks
