import RCompress.Algorithms.Waves.ProbePopulations

open RCompress.LZ.Wave.Joint.Probe Normal.DP

def code {n : Nat} (s : List (Key n)) :=
  s.foldl (fun m k => m + 2^((k.map Fin.val).getD n)) 0

def main : IO Unit := do
  IO.println "n,states,lookups,array_elements,layer_elements"
  for n in [:14] do
    let direct := addresses n
    let old := subsets (edges n)
    let nums := direct.map code
    unless nums == List.range (2^n) && (old.map code).mergeSort == nums &&
        moves direct == moves old do throw <| IO.userError "addressing"
    let levels := (List.range (n+1)).map (fun j => (layer old j).length)
    let pairs := levels.zip (0::levels)
    let peak := (pairs.map (fun t => t.1+t.2)).foldl max 0
    IO.println s!"{n},{old.length},{moves direct},{direct.length},{peak}"
