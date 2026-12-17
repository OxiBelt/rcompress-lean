import RCompress.Algorithms.Reservation.GrowingStorage
import RCompress.Spec.EchoCut

namespace Experiments.OASpaceStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "bits,n,strategy,drains,maxCells,maxUsed,maxQueue,maxStaged,peak,writes,finalHeld"
  let some std := standard | throw <| IO.userError "standard"
  for (bits,n) in [(10,3),(10,511),(10,1008),(12,2571),(16,65520),(17,65537),(18,131071)] do
    let xs := (List.range n).map fun i => UInt8.ofNat (i*131+3)
    let front := Echo.begin ⟨bits,false⟩ xs
    let tail := Echo.again n
    for pol in [Strategy.terminal,.minimax,.powers] do
      let q : Settings := ⟨pol,n+n⟩
      let mut f := Growth.begin q std.context (ordinary std) false
      let mut maxCells := 0
      let mut maxUsed := 0
      let mut maxQueue := 0
      let mut maxStaged := 0
      let mut peak := 0
      let mut work := 0
      let mut drains := 0
      let parts := [[],front.take 1,front.drop 1 |>.take (front.length-2),front.drop (front.length-1),
        [],tail.take 1,tail.drop 1,[]]
      for input in parts do
        let a := f.feed input
        maxStaged := max maxStaged a.out.size
        f := a.drain
        let b := f.state.stored
        let r := b.tape.base
        let limit := q.bound f.state.window
        unless r.cells.size ≤ limit && r.cells.size ≤ 2*r.used && r.used ≤ min f.state.window b.delivered &&
            f.control.pending.length ≤ limit.log2+2 && f.control.bill.peak ≤ 3*r.used &&
            f.control.bill.writes ≤ 4*r.used && b.delivered == a.state.stored.size &&
            b.delivered ≤ q.limit && f.out.isEmpty do throw <| IO.userError "bound"
        maxCells := max maxCells r.cells.size
        maxUsed := max maxUsed r.used
        maxQueue := max maxQueue f.control.pending.length
        peak := max peak f.control.bill.peak
        work := max work f.control.bill.writes
        drains := drains+1
      unless f.finish && f.state.stored.size == q.limit do throw <| IO.userError "terminal"
      IO.println s!"{bits},{n},{repr pol},{drains},{maxCells},{maxUsed},{maxQueue},{maxStaged},{peak},{work},{f.state.stored.tape.base.cells.size}"

end Experiments.OASpaceStudy
