import RCompress.Algorithms.Reservation.TokenGrouping
import RCompress.Algorithms.Reservation.SeedScheduled
import RCompress.Algorithms.Reservation.IntermediateCommit

namespace Experiments.NYRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "w,targetWidth,tests,accepted,rejected,totalBytes"
  for w in [0,1,2,3,7,16,31,63,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    for step in [0,1,2,3,4,7,15,32] do
      let mut n := 0
      let mut ok := 0
      let mut total := 0
      for m in [0,1,3,7,15] do
        let h := (List.range m).map fun i => UInt8.ofNat (i*17+3)
        let a := Scheduled.seed .terminal w h
        for d in [0,1,2,3,7,w,w+1] do
          let ts := [Token.lit 3,.copy d 7,.lit 0,.copy 2 15,.lit 17,.copy 3 12]
          for parts in [Scheduled.group step ts,[[],ts],[ts,[]],[ts.take 3,[],ts.drop 3]] do
            for k in [0,1,8,16,36,37,38] do
              let actual := chunks p a k parts
              unless actual == bytesOf (feed p (LZ.start p h k) ts) do
                throw <| IO.userError "tail"
              n := n+1
              if let some xs := actual then
                total := total+xs.length
                ok := ok+1
      IO.println s!"{w},{step},{n},{ok},{n-ok},{total}"

end Experiments.NYRunStudy
