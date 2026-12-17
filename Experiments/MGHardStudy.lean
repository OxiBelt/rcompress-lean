import RCompress.Formats.Brotli.Segmentation.SnapshotGap

namespace Experiments.MGHardStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank Tile.Bank.Gap

def run : IO Unit := do
  IO.println "first,second,work0,work1,work2,points,middle,selectedBySmallPrices,earlyTrap"
  for a in [:17] do
    for b in [:17] do
      let qs := runs a b
      let bills := (sweep words qs 4).toList
      let choices := front words qs 4
      let mid := choices.any (fun x => x.1 == 1)
      let mut selected := false
      for s in [:17] do
        for u in [:17] do
          if s+u == 0 then continue
          let cost := fun x : Bill => s*x.slots+u*x.work
          if bills.all (fun x => cost (price words 1 qs) ≤ cost x) then selected := true
      let p := fun i => (price words i qs).work
      let trap := p 0 < p 1 && p 2 < p 0
      if a == 2 && b == 4 && (!mid || selected) then throw <| IO.userError "unsupported"
      if a == 0 && b == 4 && !trap then throw <| IO.userError "premature"
      IO.println s!"{a},{b},{p 0},{p 1},{p 2},{choices.length},{mid},{selected},{trap}"

end Experiments.MGHardStudy
