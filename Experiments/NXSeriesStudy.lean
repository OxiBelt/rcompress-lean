import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ScheduledSeries

namespace Experiments.NXSeriesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "window,cases,decoded,malformed,limit,emptyPackets,lateFault"
  for w in [0,1,2,3,4,7,15,31,64,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut cases := 0
    let mut yes := 0
    let mut invalid := 0
    let mut limit := 0
    let mut late := 0
    let mut gaps := 0
    for sz in [0,1,3,7,15] do
      let h := (List.range sz).map fun i => UInt8.ofNat (i*13)
      let a := Buffer.start (Joint.schedule 2 3 1 w) h
      for x in [Token.lit 70,.copy 0 3,.copy 1 3,.copy 2 9,.copy 4 11,.copy w 7] do
        for y in [Token.lit 0,.copy 1 258,.copy 0 3,.copy 3 5,.copy 7 11] do
          let ts := [Token.lit 12,x,y,.lit 31]
          for i in [0:5] do
            for j in [i:5] do
              let chunks := [ts.take i,[],(ts.drop i).take (j-i),ts.drop j]
              for k in [0,1,2,9,14,29,271] do
                let result := Batch.observe (Batch.sequence p a k chunks)
                match result, feed p (LZ.start p h k) ts with
                | .ok s,.ok t =>
                  unless s == t do throw <| IO.userError "done"
                  yes := yes+1
                | .error e,.error f =>
                  unless e == f do throw <| IO.userError "fault"
                  if e == .invalid then invalid := invalid+1 else limit := limit+1
                  if i == 1 && k > 0 then late := late+1
                | _,_ => throw <| IO.userError "result"
                cases := cases+1
                gaps := gaps+(chunks.filter List.isEmpty).length
    IO.println s!"{w},{cases},{yes},{invalid},{limit},{gaps},{late}"

end Experiments.NXSeriesStudy
