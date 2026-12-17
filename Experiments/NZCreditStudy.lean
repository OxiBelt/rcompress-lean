import RCompress.Algorithms.Reservation.ScheduledCeiling

namespace Experiments.NZCreditStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "rule,window,credit,policy,blocks,priorBytes,ceiling,used,held,serialWrites,scheduledPeak"
  for rule in [WindowRule.rfc,.inclusive] do
    for w in [0,1,127,1024,131072,2^23,2^40] do
      let src : Sources := ⟨w,#[],rule⟩
      for limit in [0,1,17,127,4096,131072] do
        let size := Frames.ceiling src limit
        for s in [Strategy.terminal,.minimax,.powers] do
          let mut a := Buffer.create (s.plan size)
          let mut n := 0
          let mut blocks := 0
          for k in [1,7,15,31,63,127,255,511,1024,2048,4096] do
            if n+k > limit || k > Zstd.blockLimit w then break
            let b := Zstd.selectBlock false (List.replicate k (UInt8.ofNat blocks))
            let some (out,_) := buffered src noTracks a.ring n (limit-n) b |
              throw <| IO.userError "block"
            a := Batch.push a out
            n := n+out.size
            blocks := blocks+1
            let used := min src.ceiling n
            unless a.ring.used == used && a.ring.cells.size ≤ min w limit &&
                a.ring.cells.size ≤ 2*used && a.control.bill.peak ≤ 3*used &&
                a.control.bill.writes ≤ 4*used do throw <| IO.userError "allocation"
          IO.println s!"{repr rule},{w},{limit},{repr s},{blocks},{n},{size},{a.ring.used},{a.ring.cells.size},{a.control.bill.writes},{a.control.bill.peak}"

end Experiments.NZCreditStudy
