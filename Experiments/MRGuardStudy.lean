import RCompress.Formats.Brotli.Snapshots.Order.CachedGuard

namespace Experiments.MRGuardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,labels,units,requests,reject,paid,outside"
  for n in [0,7,8,9,17,33,63,129,217,512] do
    for k in [1,3,5,7] do
      let xs := (List.range n).map fun i => (i/9+i%2)%k
      let mut row := Ranges.seedRow xs
      let mut seen := 0
      let mut rejected := 0
      let mut paid := 0
      let mut outside := 0
      for u in [1:Ranges.groups xs+2] do
        let low := Ranges.charge row k n u
        for inc in [0,low,low+1,Page.charge xs] do
          let a := Ranges.filter defaultPolicy k xs row u inc
          let b := Prune.check independent defaultPolicy k xs u inc
          unless a == b do throw <| IO.userError "guard changed"
          match a with
          | .outside => outside := outside+1
          | .rejected => rejected := rejected+1
          | .tried _ => paid := paid+1
          seen := seen+1
        row := Ranges.update row u
      IO.println s!"{n},{k},{Ranges.groups xs+1},{seen},{rejected},{paid},{outside}"

end Experiments.MRGuardStudy
