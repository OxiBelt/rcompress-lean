import Checks.Common

namespace Checks
open RCompress PrefixCode PM

def books : IO Unit := do
  for bs in Experiments.boundedWords 8 do
    let mask := bs.map (· == 1)
    for k in [:12] do
      verify "packed rank" (rank (Wire.pack mask) k == (mask.take k).count true)
      verify "rank reads" (reads (Wire.pack mask) k == min (Wire.pack mask).length (max 1 ((k+7)/8)))
  for (n,b) in [(2,1),(3,2),(4,2),(17,5),(19,7),(30,15),(256,11),(286,15),(704,15)] do
    for salt in [0,1,11,31] do
      let counts := (List.range n).map (fun i => (i*salt*17) % 101)
      let code := fast counts b
      verify "packed equality" (code == train counts b && code == compact counts b)
      verify "canonical occupancy" (decide (Fits code b) && used code b == 2^b && code.length == n &&
        code.all (· > 0))
      let ws := counts.mergeSort
      let scaled := adjusted b ws
      let picks := shortened scaled b
      verify "nested counts" (picks == selection scaled b && picks == picks.mergeSort &&
        mass picks == (n-1)*2^b)
      verify "exact workspace" (((trace scaled scaled (b-2)).map List.length).sum == bytes n n (b-2))
  let w := [1,1,1,1,1,100]
  verify "infeasible depth" ((oracle w 2).isNone)
  verify "zero-cost tie" (encode [0,0] 2 == [2,1] && fast [0,0] 2 == [1,1])
  verify "skewed lower cap" (pathCost w (fast w 3) == 214 && pathCost w (fast w 4) == 117)
  IO.println "packed package-merge masks, optimal widths and exact reservations passed"

end Checks
