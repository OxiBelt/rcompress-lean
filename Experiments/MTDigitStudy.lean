import RCompress.Formats.Brotli.Snapshots.Order.FifthDigit

namespace Experiments.MTDigitStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "priorLimit,width,points,leftMisses,rightMisses,peakLeftAdjusted,peakRight"
  for limit in [0,1,16,255,16380] do
    for w in [:7] do
      let mut l := 0
      let mut r := 0
      for p in [:limit+1] do
        let q := Point.mk p w
        if unpackLeft q.leftCost != q then l := l+1
        if unpackRight q.rightCost != q then r := r+1
      unless w > 4 || l+r == 0 do throw <| IO.userError "loss digit"
      let last := Point.mk limit w
      IO.println s!"{limit},{w},{limit+1},{l},{r},{last.leftCost+4},{last.rightCost}"

end Experiments.MTDigitStudy
