import RCompress.Algorithms.Waves.CoverMasks

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "width,shift,combinations,clear,current_only_wrong"
  for n in [3,5,7] do
    for k in [0,1,2,3,5,7,9] do
      let mut possible := 0
      let mut wrong := 0
      for p in [:2^n] do
        let z := cover p k
        for m in [:2^n] do
          let ok := z &&& m == 0
          let old := (List.range k).all (fun j => p &&& (m <<< j) == 0)
          unless ok == old do throw <| IO.userError "clear"
          if ok then possible := possible+1
          if !ok && p &&& m == 0 then wrong := wrong+1
      IO.println s!"{n},{k},{4^n},{possible},{wrong}"
