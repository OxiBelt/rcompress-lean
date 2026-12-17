import RCompress.Algorithms.Reservation.SeedScheduled
import RCompress.Algorithms.Reservation.ForecastRelease
import RCompress.Algorithms.Reservation.FinalOutput

namespace Experiments.NYLastStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "w,requests,success,rejected,terminalBytes,omittedGrowthSlots,omittedRequests"
  for w in [0,1,2,7,32,256,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut count := 0
    let mut ok := 0
    let mut bytes := 0
    let mut slots := 0
    let mut work := 0
    for m in [0,1,7,31,127] do
      let h := (List.range m).map fun i => UInt8.ofNat (i*133)
      let a := Scheduled.seed .minimax w h
      for d in [0,1,2,3,7,8,15,m,m+1,w,w+1] do
        for n in [2,3,7,31,127,258,259] do
          for bound in [0,1,n,n+1] do
            let ts := [Token.lit 3,.copy d n]
            let out := Scheduled.finish p a bound ts
            unless out == bytesOf (feed p (LZ.start p h bound) ts) do
              throw <| IO.userError "terminal"
            count := count+1
            if let some xs := out then
              let cost := Batch.forecast a.control a.ring.used [xs.length]
              slots := slots+cost.slots
              work := work+cost.requests
              bytes := bytes+xs.length
              ok := ok+1
    IO.println s!"{w},{count},{ok},{count-ok},{bytes},{slots},{work}"

end Experiments.NYLastStudy
