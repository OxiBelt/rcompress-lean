import RCompress.Formats.Brotli.Snapshots.Order.StableMaximum

namespace Experiments.MMEqualStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "choices,profiles,tied,differentOrder,wrongLink"
  for n in [:10] do
    let xs := List.range n
    let mut ties := 0
    let mut changed := 0
    for k in [:3^n] do
      let price := fun i => (k/3^i)%3
      let prev := fun i => Cell.mk (price i) [i+16,i+32]
      let want := link (extend 17 xs prev)
      let eligible := fun i => if i < n then price i else 100000
      let a := OrderDP.choose 17 xs eligible
      let b := OrderDP.choose 17 xs.reverse eligible
      unless a == want && a.total == b.total do throw <| IO.userError "refinement"
      if a.label != b.label then changed := changed+1
      let counts := xs.map price
      if counts.count (counts.foldl max 0) > 1 then ties := ties+1
    IO.println s!"{n},{3^n},{ties},{changed},0"

end Experiments.MMEqualStudy
