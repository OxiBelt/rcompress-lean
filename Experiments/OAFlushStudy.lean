import RCompress.Algorithms.Reservation.GrowingDelivery

namespace Experiments.OAFlushStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "window,limit,strategy,batches,bytes,growth,peak,lastHeld,spare"
  for w in [0,1,2,31,1024,2^24-16,2^30-16] do
    for k in [0,1,2,7,31,128,1024,131071] do
      for pol in [Strategy.terminal,.minimax,.powers] do
        let q : Settings := ⟨pol,k⟩
        let mut b : Bank := {}
        let mut c := Buffer.init (q.plan w)
        let mut sent : Bytes := []
        let mut batches := 0
        let mut growth := 0
        let mut peak := 0
        let mut slack := 0
        for size in [0,1,1,5,29,3,127,0,271,1024,0,4096] do
          let n := min (k-sent.length) size
          let payload := List.replicate n (UInt8.ofNat (batches+17))
          let prior := b.tape.base.cells.size
          let now := Growth.flush c (b.add payload)
          c := now.1
          b := now.2
          sent := sent++payload
          let cap := b.tape.base.cells.size
          unless b.tape.base.retained == LZ.retain w sent && b.delivered == sent.length &&
              b.tape.out.isEmpty && cap == c.bill.held && cap ≤ min w k &&
              c.bill == atDemand (min w sent.length) (q.plan w) do throw <| IO.userError "emit"
          if cap > prior then growth := growth+1
          if b.tape.base.used < cap then slack := slack+1
          peak := max peak cap
          batches := batches+1
        IO.println s!"{w},{k},{repr pol},{batches},{sent.length},{growth},{peak},{c.bill.held},{slack}"

end Experiments.OAFlushStudy
