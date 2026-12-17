import RCompress.Formats.Brotli.Snapshots.CountGrid
import RCompress.Formats.Brotli.Snapshots.Intervals

namespace Experiments.MJGapStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  IO.println "branches,profiles,indices,beyond,emptyIntervals"
  for n in [:6] do
    let rs := (List.range n).map Snapshots.state
    let mut indices := 0
    let mut bad := 0
    let mut zeros := 0
    for k in [:4^n] do
      let w := fun q => k/4^(Snapshots.slot q)%4
      let actual := rs.flatMap fun q => (List.range (w q)).map (fun j => (q,j))
      unless Ordinal.size w rs == actual.length do throw <| IO.userError "mass"
      for i in [:actual.length+2] do
        let entry := Ordinal.locate w rs i
        unless entry == actual[i]? do throw <| IO.userError "selection"
        if let some (r,v) := entry then
          unless v < w r && Ordinal.lower w r rs+v == i do throw <| IO.userError "address"
          indices := indices+1
        else bad := bad+1
      zeros := zeros+(rs.filter (fun r => w r == 0)).length
    IO.println s!"{n},{4^n},{indices},{bad},{zeros}"

end Experiments.MJGapStudy
