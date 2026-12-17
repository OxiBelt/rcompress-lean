import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.CompactTransfer

namespace Experiments.OCBatchStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "capacity,tests,bytes,growth,stable,shortened,maxSkipped"
  for w in [0,1,3,7,31,1008,4096,32768,65520] do
    let mut tests := 0
    let mut bytes := 0
    let mut growth := 0
    let mut shorter := 0
    let mut most := 0
    for pol in [Scheduled.Strategy.terminal,.minimax,.powers] do
      let mut state := Buffer.create (pol.plan w)
      for n in [0,1,3,13,127,w-1,w,w+1,3*w+7,131072] do
        let a := (Array.range n).map fun i => UInt8.ofNat (i*3+i/11+tests)
        let b := Buffer.Batch.push state a
        let x := Compact.push state a
        unless x.control == b.control && x.ring == b.ring do throw <| IO.userError "state"
        if state.ring.cells.size < x.ring.cells.size then growth := growth+1
        else
          if x.ring.cells.size < n then shorter := shorter+1
          most := max most (n-x.ring.cells.size)
        state := x
        bytes := bytes+n
        tests := tests+1
    IO.println s!"{w},{tests},{bytes},{growth},{tests-growth},{shorter},{most}"

end Experiments.OCBatchStudy
