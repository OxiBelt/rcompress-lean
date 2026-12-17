import RCompress.Formats.Brotli.Snapshots.Order.CachedSpan

namespace Experiments.MRTwinStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,periods,slots,doublings,queries,pastEnd"
  for n in [0,1,7,8,9,17,64,129,257,511,1024,2048] do
    let xs := (List.range n).map fun i => (i/57*31+i%5)%16
    let a := xs.toArray
    let mut band := Ranges.init Zeta.word xs
    let mut qs := 0
    let mut outside := 0
    let mut steps := 0
    let last := Ranges.groups xs+3
    for u in [1:last+1] do
      unless band.width == 2^u.log2 do throw <| IO.userError "scale"
      let size := Page.amount (8*u) n
      for i in [:size+2] do
        let got := Ranges.Band.ask Zeta.word band u i
        let want := key (Page.chunk a (8*u) i)
        unless got == want do throw <| IO.userError "index"
        qs := qs+1
        if i ≥ size then outside := outside+1
      let width := band.width
      band := Ranges.Band.refresh Zeta.word band u
      if width != band.width then steps := steps+1
    IO.println s!"{n},{last},{band.masks.size},{steps},{qs},{outside}"

end Experiments.MRTwinStudy
