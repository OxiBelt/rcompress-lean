import RCompress.Formats.Brotli.Snapshots.Order.ShortCharge

namespace Experiments.MPPointStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "unit,last,priorPages,points,pairs,covered,strictTotalMisses,worstGap"
  for u in [1,2,4,8] do
    for t in [1,4*u,8*u-1,8*u] do
      for k in [1,4,8,16] do
        let ps := (List.range (4*k+1)).flatMap fun a => (List.range 5).map (Point.mk a)
        let mut dom := 0
        let mut misses := 0
        let mut worst := 0
        for a in ps do
          let x := a.bytes u t (k+1)
          for b in ps do
            let y := b.bytes u t (k+1)
            if a.covers b then
              unless x ≤ y do throw <| IO.userError "point order"
              dom := dom+1
            if a.total < b.total && x > y then
              misses := misses+1
              worst := max worst (x-y)
        if t == 8*u && misses != 0 then throw <| IO.userError "full pages"
        IO.println s!"{u},{t},{k},{ps.length},{ps.length^2},{dom},{misses},{worst}"

end Experiments.MPPointStudy
