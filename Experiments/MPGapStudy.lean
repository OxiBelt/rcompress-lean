import RCompress.Formats.Brotli.Snapshots.Order.InteriorPoint

namespace Experiments.MPGapStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "maxWidth,priorLimit,points,extremePairs,triples,interior,strictPriceWins"
  for w in [:5] do
    for limit in [4,8,16,32,64] do
      let ps := (List.range (limit+1)).flatMap fun i => (List.range (w+1)).map (Point.mk i)
      let mut pairs := 0
      let mut triples := 0
      let mut interior := 0
      let mut wins := 0
      for l in ps do
        for r in ps do
          if l.leftCost > r.leftCost || r.rightCost > l.rightCost then continue
          pairs := pairs+1
          for x in ps do
            if l.leftCost > x.leftCost || r.rightCost > x.rightCost then continue
            triples := triples+1
            if l.covers x || r.covers x then continue
            unless l.gap r && x == r.missing do throw <| IO.userError "missing point"
            interior := interior+1
            let pages := limit/4+1
            if x.bytes 2 4 pages < min (l.bytes 2 4 pages) (r.bytes 2 4 pages) then
              wins := wins+1
      if w < 4 && interior > 0 then throw <| IO.userError "unexpected interior"
      IO.println s!"{w},{limit},{ps.length},{pairs},{triples},{interior},{wins}"

end Experiments.MPGapStudy
