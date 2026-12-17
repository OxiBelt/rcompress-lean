import RCompress.Formats.Brotli.Snapshots.LinearColumns

namespace Experiments.MILinearStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "word,cells,steadySteps,additions,root,largest,rootBits,maxBits"
  for n in [:129] do
    let v := Snapshots.fast n
    let a := Snapshots.counts n
    unless a == v.cells && v.a == Snapshots.total n do
      throw <| IO.userError "matrix"
    let maximum := a.foldl max 0
    let bits := fun k : Nat => if k ≤ 1 then 0 else Nat.log2 (k-1)+1
    IO.println s!"{n},12,{n-3},{16*(n-3)},{v.a},{maximum},{bits v.a},{bits maximum}"

end Experiments.MILinearStudy
