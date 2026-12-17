import RCompress.Formats.Brotli.Snapshots.Order.SumCoverage

namespace Experiments.MOArrayStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,slots,compared,peak,total,emptyMask,fullMask"
  for n in [0,1,4,8,12,15] do
    for b in [0,1,16,64,256] do
      let xs := (List.range b).map fun i => (i*i*17 + 37*i)%2^n
      let a := natural.gatherAll n xs
      let mut total := 0
      let mut peak := 0
      for m in [:2^n] do
        let v := natural.read a m
        let check := xs.countP fun x => contains x m
        unless v == check do throw <| IO.userError "direct query"
        total := total + v
        peak := max peak v
      let atEmpty := natural.read a 0
      let all := natural.read a (2^n-1)
      unless all == b && atEmpty == xs.count 0 do throw <| IO.userError "bounds"
      IO.println s!"{n},{b},{a.size},{2^n*b},{peak},{total},{atEmpty},{all}"

end Experiments.MOArrayStudy
