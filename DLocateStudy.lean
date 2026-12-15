import RCompress.Formats.Deflate.DLocateModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse.Flank

namespace DLocateStudy

def verify (n : Nat) (rows : List (List Nat)) : IO Unit := do
  let mut checked := 0
  let mut inside := 0
  let mut reread := 0
  let mut peak := 0
  for xs in rows do
    let grid := table xs
    unless grid.size == n && grid[n]?.isNone do throw <| IO.userError "size"
    for (x,i) in xs.zipIdx do
      let some s := grid[i]? | throw <| IO.userError "site"
      let back := ((xs.take i).reverse.takeWhile (· == x)).length
      let front := ((xs.drop (i+1)).takeWhile (· == x)).length
      unless s.width == x && s.offset == back && s.start+back == i && s.more == back+front do
        throw <| IO.userError "bounds"
      if back > 0 && front > 0 then inside := inside+1
      reread := reread+back+front
      peak := max peak (back+front)
      checked := checked+1
  IO.println s!"{n},{rows.length},{checked},{inside},{reread},{peak}"

end DLocateStudy

def main : IO Unit := do
  IO.println "length,inputs,sites,interior,equal_neighbors,max_neighbors"
  for n in [:15] do
    let xs := (List.range (2^n)).map fun i =>
      (List.range n).map fun k => if i.testBit k then 1 else 2
    DLocateStudy.verify n xs
  DLocateStudy.verify 318 ((List.range 318).map (fun k =>
    (List.range 318).map (fun i => (i/(k+1))%16)))
