import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.CompactCeiling

namespace Experiments.OCOnlyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "window,trials,atCeiling,freeCells,growth,strict,saved"
  for w in [0,1,2,3,7,31,127,1008,4096] do
    let mut count := 0
    let mut full := 0
    let mut spare := 0
    let mut growth := 0
    let mut strict := 0
    let mut savedTotal := 0
    for pol in [Scheduled.Strategy.terminal,.minimax,.powers] do
      for h in [0,1,w/2,w-1,w,w+1,3*w+4] do
        let a := Buffer.Batch.push (Buffer.create (pol.plan w)) (Array.replicate h 98)
        let cap := a.ring.cells.size
        for n in [0,1,cap-1,cap,cap+1,w-1,w,w+1,w*3+7] do
          let b := Compact.push a (Array.replicate n 111)
          let less := Compact.saved a.control.bill b.control.bill n
          unless less == (if cap == w then n-w else 0) do throw <| IO.userError "criterion"
          if cap == w then full := full+1
          if a.ring.used < cap then spare := spare+1
          if cap < b.ring.cells.size then growth := growth+1
          if less > 0 then strict := strict+1
          savedTotal := savedTotal+less
          count := count+1
    IO.println s!"{w},{count},{full},{spare},{growth},{strict},{savedTotal}"

end Experiments.OCOnlyStudy
