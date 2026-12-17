import RCompress.Formats.Brotli.Snapshots.Order.MaskDecisions

namespace Experiments.MTGuardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,positions,periods,attempts,screened,solved,outside,same"
  for k in [1,2,3,5,7,9] do
    for n in [0,7,8,9,17,32,65,129,260] do
      let xs := if k == 9 && n == 260 then Witness.row else
        (List.range n).map fun i => (i/7+i%2)%k
      let mut row := Ranges.seedRow xs
      let mut passes := 0
      let mut hits := 0
      let mut outside := 0
      let mut same := 0
      for u in [1:Ranges.groups xs+2] do
        let low := Ranges.charge row k n u
        for inc in [0,low-1,low,low+1,Page.charge xs] do
          let left := Scored.check .delayed defaultPolicy k n u row inc
          let right := Scored.check .immediate defaultPolicy k n u row inc
          let ref := Prune.check independent defaultPolicy k xs u inc
          unless left == right && left == ref do throw <| IO.userError "gather"
          same := same+1
          match left with
          | .outside => outside := outside+1
          | .rejected => hits := hits+1
          | .tried _ => passes := passes+1
        row := Ranges.update row u
      IO.println s!"{k},{n},{Ranges.groups xs+1},{same},{hits},{passes},{outside},{same}"

end Experiments.MTGuardStudy
