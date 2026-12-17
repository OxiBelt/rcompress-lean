import RCompress.Formats.Brotli.Snapshots.Order.DirectMasks

namespace Experiments.MTMaskStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,positions,periods,pages,repeated,maximum,terminal"
  for k in [1,2,5,9,15,16] do
    for n in [0,1,9,17,33,65,129,260,512,1024] do
      let xs := (List.range n).map fun i => (i/23+i%2)%k
      let mut b := Ranges.seedRow xs
      let mut pages := 0
      let mut duplicate := 0
      let mut peak := 0
      let mut last := 0
      let limit := Ranges.groups xs+1
      for u in [1:limit+1] do
        let s := Scored.collect b n u
        let ref := Scored.summarize (family u xs)
        unless s == ref && s.count ≤ 8*u do throw <| IO.userError "mask row"
        pages := pages+s.masks.length+1
        let all := s.tail :: s.masks
        duplicate := duplicate+all.length-all.eraseDups.length
        peak := max peak (all.foldl max 0)
        last := max last s.count
        b := Ranges.update b u
      IO.println s!"{k},{n},{limit},{pages},{duplicate},{peak},{last}"

end Experiments.MTMaskStudy
