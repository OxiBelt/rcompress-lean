import RCompress.Formats.Brotli.Snapshots.Order.ThirdDecision

namespace Experiments.MTHiddenStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "cap,kind,unit,tail,pages,before,after,thirdScore,improved"
  for cap in [0,512] do
    for (ps,kind) in [Witness.specimen.earlier,
        [Witness.common,Witness.common,List.range 5,List.range 5] ++
          List.replicate 12 Witness.allPage].zipIdx do
      for u in [2,3,4,5,6] do
        for t in [1:8*u+1] do
          let f := Family.mk ps (List.replicate t 8)
          let a := f.prepare Zeta.units 3 cap 9
          let l := sumOrder 9 ps.length (Scored.root a .sum)
          let r := bodyOrder 9 ps.length (Scored.root a .body)
          if !decide (l.point.refineGap r.point u t f.pages) then continue
          let c := Scored.root a .two
          let x := Scored.earlier u t f.pages l r
          let y := third 9 ps.length r.point x c
          let old := x.point.bytes u t f.pages
          let newPrice := y.point.bytes u t f.pages
          let check := f.better u x.order c.rev.reverse
          unless y == showOrder f check && (decide (newPrice < old) == (kind == 0)) do
            throw <| IO.userError "wrong winner"
          IO.println s!"{cap},{kind},{u},{t},{f.pages},{old},{newPrice},{c.total},{decide (newPrice < old)}"

end Experiments.MTHiddenStudy
