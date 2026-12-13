import Checks.Common

namespace Checks
open RCompress LZ Zstd Zstd.BitPath

def admitted (g : Graph) (i : Nat) : List Token → Bool
  | [] => g.input.size ≤ i
  | t :: ts => (g.edges i).contains t && admitted g (i+t.size) ts

def bitPaths : IO Unit := do
  let mut problems := 0
  let mut proposed := 0
  for xs in Experiments.boundedWords 8 do
    let reference := enumerate Group.limits [] xs
    for (k,d,l) in [(7,0,2),(4,2,1),(8,3,3),(131072,131071,131071)] do
      let g := Estimate.graph k 1 d xs
      let candidates := reference.filter fun ts =>
        admitted g 0 ts && (Group.groups 0 ts).all (fun q => q.literals ≤ l)
      let ts := (BitPath.source l k 1 d).tokens xs
      verify "path membership" (candidates.contains ts)
      verify "minimum sequence cost" (candidates.all (fun path => score ts ≤ score path))
      let t := BitPath.build g l
      verify "width and length" (t.all (·.length ≤ 3) && t.size == xs.length+1)
      verify "charge limit" (charges g l (cache g) (view t) ≤ xs.length * (l+1) * (4*k))
      proposed := proposed+candidates.length
      problems := problems+1
    let via := Group.frame (Group.engine (full 1) false) 31 xs
    let optimum := Group.frame (Group.engine Estimate.oracle false) 31 xs
    verify "complete byte oracle" (via.length == optimum.length)
  IO.println s!"checked {problems} entropy path problems with {proposed} admitted alternatives"
  for xs in [Experiments.HeaderThreshold.source,Experiments.PriceLoss.binary,
      Experiments.PriceLoss.bytes,Experiments.BlockSwitch.source,
      (List.range 64).map fun i => UInt8.ofNat (i%4)] do
    let guess := Estimate.source 31 32 8
    let assist := guided 31 32 8
    let picked := (full 32).tokens xs
    verify "guided minimum" (score (assist.tokens xs) ≤ score (guess.tokens xs) &&
      score picked ≤ score (assist.tokens xs))
    for opt in [true,false] do
      let wire := Group.frame (Group.engine (full 32) opt) 64 xs
      verify "three-label decoder" (Zstd.decode http xs.length wire == some xs)
  IO.println "wire and header threshold examples passed"

end Checks
