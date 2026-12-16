import RCompress.Algorithms.Waves.ExactJump

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "width,cap,pairs,refused,strict_gap,exact,difference"
  for w in [3,5,7] do
    for cap in [0,1,2,3,4,5,6,7,9,14,15] do
      let mut refused := 0
      let mut gap := 0
      let mut exactLen := 0
      let mut greedy := 0
      for p in [:2^w] do
        let menu := ladder p 4
        for m in [:2^w] do
          let k := takeLevel m cap menu
          let len := ((List.range cap).takeWhile fun j => p &&& (m <<< j) == 0).length
          let z := longest m cap menu
          unless z == len && k ≤ len && len ≤ 2*k && k == (if len = 0 then 0 else 2^len.log2) do
            throw <| IO.userError "jump"
          if k = 0 then refused := refused+1
          if k < len then gap := gap+1
          exactLen := exactLen+len
          greedy := greedy+(z-k)
      IO.println s!"{w},{cap},{4^w},{refused},{gap},{exactLen},{greedy}"
