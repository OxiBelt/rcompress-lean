import RCompress.Formats.Brotli.Snapshots.Order.MiddleTesting

namespace Experiments.MTMiddleStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "prior,unit,tail,pages,eligibleCases,winCases,prices,nonwinners"
  let mut total := 0
  for p in [0,4,12,28,60,124,252] do
    for u in [1,2,4,8] do
      for n in [9,10,16,17,32,33,65] do
        let l := Point.mk (p+2) 0
        let r := Point.mk p 4
        for t in [1:8*u+1] do
          if !decide (l.refineGap r u t n) then continue
          let mut hit := 0
          let mut eligible := 0
          let mut prices := #[]
          for q in [p:p+3] do
            for w in [:3] do
              let c := Point.mk q w
              if l.leftCost > c.leftCost || r.rightCost > c.rightCost then continue
              let fee := c.bytes u t n
              if !prices.contains fee then prices := prices.push fee
              eligible := eligible+1
              let win := decide (fee < min (l.bytes u t n) (r.bytes u t n))
              unless win == (q == p+1) && (!win || c == r.missing) do
                throw <| IO.userError "projection"
              if win then hit := hit+1
          total := total+hit
          IO.println s!"{p},{u},{t},{n},{eligible},{hit},{prices.size},{eligible-hit}"
  unless total > 0 do throw <| IO.userError "empty"

end Experiments.MTMiddleStudy
