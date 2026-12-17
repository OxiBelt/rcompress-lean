import RCompress.Formats.Shared.Masks.DemandJoin

namespace Experiments.MHMergeStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  IO.println "requests,patterns,coordinates,positive,smallerRejected"
  for n in [:6] do
    let mut positive := 0
    let mut tests := 0
    for id in [:9^n] do
      let xs := (List.range n).map fun j =>
        let k := id/9^j%9
        Need.mk (k/3) (k%3)
      for i in [:4] do
        let selected := (xs.filter (fun x => x.key == i)).map Need.limit
        let v := demand xs i
        unless v == selected.foldl max 0 && v == demand xs.reverse i &&
            v == max (demand (xs.take 2) i) (demand (xs.drop 2) i) do
          throw <| IO.userError "split"
        if v > 0 then
          unless selected.contains v do throw <| IO.userError "witness"
          positive := positive+1
        for u in [:3] do
          unless (v ≤ u) == selected.all (fun k => k ≤ u) do throw <| IO.userError "least"
          if u < v then tests := tests+1
    IO.println s!"{n},{9^n},{4*9^n},{positive},{tests}"

end Experiments.MHMergeStudy
