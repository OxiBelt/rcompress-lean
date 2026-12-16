import RCompress.Algorithms.Waves.JumpPolicy

open RCompress.LZ.Wave.Local.Skip

def main : IO Unit := do
  IO.println "width,mode,pairs,overlap,empty,search,advanced,exact"
  for w in [3,5,7] do
    for (mode,id) in options.zipIdx do
      let mut front := 0
      let mut ends := 0
      let mut more := 0
      let mut total := 0
      let mut optimal := 0
      for p in [:2^w] do
        let base := search p 4 mode
        let test := quick base
        for m in [:2^w] do
          let cap := 15
          let k := test.choose m cap
          let len := ((List.range cap).takeWhile fun j => p &&& (m <<< j) == 0).length
          unless base.choose m cap ≤ k && k ≤ len && (mode != .binary || k == len) do
            throw <| IO.userError "policy"
          if p &&& m != 0 then front := front+1
          else if p == 0 || m == 0 then ends := ends+1
          else more := more+1
          total := total+k
          optimal := optimal+len
      IO.println s!"{w},{id},{4^w},{front},{ends},{more},{total},{optimal}"
