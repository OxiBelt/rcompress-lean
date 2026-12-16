import RCompress.Algorithms.Waves.ProbeCube

open RCompress.LZ.Wave.Joint.Probe Oracle

def number {n : Nat} (x : Input n) :=
  (x none).toNat*2^n + ((List.finRange n).map fun i => (x (some i)).toNat*2^i.val).sum

def main : IO Unit := do
  IO.println "edges,assignments,keys,checked_trees"
  for n in [:10] do
    let xs := Oracle.all n
    let codes := (xs.map number).mergeSort
    unless codes == List.range (2^(n+1)) do throw <| IO.userError "assignment"
    for x in xs do
      let y := bits n (number x)
      unless (keys n).all (fun j => x j == y j) do throw <| IO.userError "key"
    let mut checks := 0
    if n ≤ 3 then
      for t in library n do
        unless xs.all (fun x => valid x (t.path x)) do throw <| IO.userError "tree"
        checks := checks+1
    IO.println s!"{n},{xs.length},{n+1},{checks}"
