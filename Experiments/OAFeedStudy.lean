import RCompress.Algorithms.Reservation.GrowingFeed
import RCompress.Spec.EchoCut

namespace Experiments.OAFeedStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "bits,n,runs,firstHeld,finalHeld,pendingAtEnd,valid,refusedAfterByte"
  let some std := standard | throw <| IO.userError "standard"
  for (bits,n) in [(10,2),(10,7),(10,511),(10,1008),(11,2032),(16,12345),(16,65520),
      (17,65537),(18,131071)] do
    let w : Window := ⟨bits,false⟩
    let xs := (List.range n).map fun i => UInt8.ofNat (37*i+i/7+i/501)
    let front := Echo.begin w xs
    let tail := Echo.again n
    let mut live := 0
    let mut final := 0
    let mut staged := 0
    let mut ok := 0
    let mut refused := 0
    for pol in [Strategy.terminal,.minimax,.powers] do
      let q : Settings := ⟨pol,n+n⟩
      let first := (Growth.begin q std.context (ordinary std) false).feed front
      let delivered := first.drain
      unless first.out.toList == xs && delivered.out.isEmpty && !delivered.finish &&
          delivered.state.stored.tape.base.used == n do throw <| IO.userError "first"
      let last := delivered.feed tail
      let ending := last.drain
      unless last.finish && last.out.toList == xs && ending.finish && ending.out.isEmpty &&
          ending.state.stored.size == n+n && ending.control.pending.isEmpty &&
          ending.state.stored.tape.base.cells.isEmpty do throw <| IO.userError "done"
      live := live+delivered.state.stored.tape.base.cells.size
      staged := staged+last.out.size
      final := final+ending.state.stored.tape.base.cells.size
      ok := ok+1
      for byte in [0,1,255] do
        let late := (ending.feed [byte]).drain
        unless !late.finish && late.out.isEmpty && late.state.stored.size == n+n do
          throw <| IO.userError "trailing"
        refused := refused+1
    IO.println s!"{bits},{n},3,{live},{final},{staged},{ok},{refused}"

end Experiments.OAFeedStudy
