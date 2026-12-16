import RCompress.Algorithms.Waves.ProbeMenu

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "n,forms,header,fee,peak,total,frontier"
  for n in [:7] do
    let xs := Oracle.all n
    for (h,a) in [(1,1),(n+1,1),(3,2)] do
      let table := Normal.menu n
      let ps := (Normal.front h a xs).map (·.value)
      let selected := choose n h a
      let m := min h (n*a)
      let goal := Oracle.score h a selected xs
      unless ps.any (fun p => p.1 == m && p.2 ≤ goal.2) do throw <| IO.userError "peak"
      for p in ps do
        IO.println s!"{n},{table.length},{h},{a},{p.1},{p.2},{ps.length}"
