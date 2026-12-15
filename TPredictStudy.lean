import RCompress.Formats.Container.TilePredict

open RCompress RCompress.Container Tiles Tiles.Aggregate
open Tiles.Aggregate.Predict


def coarse (k : Nat) := if k == 2 then 4 else Density.last (k+1)-3
def pivots (r : Nat) := Id.run do
  let s := 2^r
  let mut out := []
  for a in [s*100/64:(s*103)/64+1] do
    let xs := List.range' 3 62
    let need := (xs.map fun k => coarse k*s-a*k).foldl max 0
    if xs.all (fun k => (a*k+need)/s == coarse k) then out := (r,a,need)::out
  return out

def main : IO Unit := do
  unless (List.range 8).all (fun r => (pivots r).isEmpty) &&
      (pivots 8).contains (8,409,59) do throw <| IO.userError "fit"
  IO.println "leading_bit,base,middle,high,distinct_extents,left_guess,right_guess,comparisons,successor"
  let starts := (List.range 106).map offset
  for k in [2:65] do
    let lo := 2^k
    let hi := 2^(k+1)
    let mid := edge k
    let points := ([lo,mid-1,mid,hi-1] ++
      (starts.flatMap fun j => [j-1,j,j+1])).filter fun i => lo ≤ i && i < hi
    let seeds := points.eraseDups
    let mut extents := []
    let mut second := 0
    let mut used := 0
    for i in seeds do
      let want := (starts.takeWhile (· ≤ i)).length-1
      let got := Predict.locate i
      unless want == got && start i ≤ got && got ≤ start i+1 &&
          (got ≤ 103) == (i < offset 104) do throw <| IO.userError "bucket"
      extents := got::extents
      used := used+1
      if got != start i then second := second+1
    IO.println s!"{k},{lo},{mid},{hi},{extents.eraseDups.length},{lower k false},{lower k true},{used},{second}"
