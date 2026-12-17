import RCompress.Formats.Brotli.Snapshots.CountGrid

namespace Experiments.MIGridStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "length,entries,previousReads,maximum,root,allStates,enumerated"
  for n in [:65] do
    let xs := Snapshots.counts n
    let mut reads := 0
    let mut compared := 0
    unless xs.size == 12 do throw <| IO.userError "width"
    for j in [:12] do
      let q := Snapshots.state j
      let h := Snapshots.read xs q
      unless h > 0 && j == Snapshots.slot q do throw <| IO.userError "location"
      if n > 0 then reads := reads + (Snapshots.edges (n-1) q).length
      if n ≤ 10 then
        unless h == (language n q).length do throw <| IO.userError "oracle"
        compared := compared+1
    IO.println s!"{n},12,{reads},{xs.foldl max 0},{Snapshots.total n},{xs.foldl (·+·) 0},{compared}"

end Experiments.MIGridStudy
