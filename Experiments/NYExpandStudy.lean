import RCompress.Algorithms.Reservation.ScheduledExpansion

namespace Experiments.NYExpandStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "window,requests,accepted,invalid,lowCredit,emitted"
  for w in [0,1,2,3,8,31,63,127,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut n := 0
    let mut ok := 0
    let mut bad := 0
    let mut low := 0
    let mut total := 0
    for strategy in [Strategy.terminal,.minimax,.powers] do
      for h in [([] : Bytes),[42],[1,2,3],List.replicate 17 7] do
        for width in [0,1,2,3,7,64] do
          for d in [0,1,2,3,4,7,31,32,w,w+1] do
            let ts := [Token.lit 61,.copy d 5,.lit 1,.copy 5 15,.copy 2 16,.copy 3 7]
            for k in [0,1,6,44,45,46] do
              let ref := feed p (LZ.start p h k) ts
              let out := Scheduled.expand strategy width p h k ts
              unless out == bytesOf ref do throw <| IO.userError "oracle"
              match ref with
              | .ok (xs,_) =>
                ok := ok+1
                total := total+xs.length
              | .error .invalid => bad := bad+1
              | .error .outputLimit => low := low+1
              n := n+1
    IO.println s!"{w},{n},{ok},{bad},{low},{total}"

end Experiments.NYExpandStudy
