import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.SnapshotFront

namespace Experiments.MGPickStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let all := (List.range 21).flatMap fun k =>
    (List.range (population d.words.depths (k+4))).map (fun i => (k+4,i))
  let first := all.filter (fun r => r.2 < 4)
  let last := all.filter (fun r => r.2+4 ≥ population d.words.depths r.1)
  let bands := all.filter (fun r => r.2%63 == 0)
  let traces := [[],all,all++all,(List.replicate 8 first).flatten,
    (List.replicate 8 last).flatten,(List.replicate 16 bands).flatten,
    (List.replicate 256 [(4,0),(12,7),(19,19),(24,0)]).flatten]
  IO.println "trace,requests,limit,slots,hits,misses,snapshots"
  for (qs,j) in traces.zipIdx do
    let candidates := (sweep d.words qs 2050).toList
    let curve := front d.words qs 2050
    let mut prior := []
    let mut count := 0
    for (b,i) in candidates.zipIdx do
      let winner := !candidates.any fun a =>
        a.slots ≤ b.slots && a.work ≤ b.work && (a.slots < b.slots || a.work < b.work)
      if winner && !prior.contains b then
        unless curve[count]? == some (i,b) do throw <| IO.userError "frontier"
        count := count+1
        IO.println s!"{j},{qs.length},{i},{b.slots},{b.hits},{b.misses},{b.work}"
      prior := b::prior
    unless count == curve.length do throw <| IO.userError "extra"

end Experiments.MGPickStudy
