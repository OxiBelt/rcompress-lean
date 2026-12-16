import Std.Data.HashSet
import RCompress.Algorithms.Waves.ProbePermute

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,orders,minimum_code,maximum_code,duplicates"
  for n in [:8] do
    let xs := orders n
    let mut seen : Std.HashSet Nat := {}
    let mut most := 0
    let mut least := (n+1)^(n+1)
    for qs in xs do
      unless qs.length == n && (edges n).all qs.contains do throw <| IO.userError "order"
      let code := qs.foldl (fun z j => z*(n+1)+((j.map Fin.val).getD n)) 0
      seen := seen.insert code
      most := max most code
      least := min least code
    unless xs.length == seen.size do throw <| IO.userError "duplicate"
    IO.println s!"{n},{xs.length},{least},{most},{xs.length-seen.size}"
