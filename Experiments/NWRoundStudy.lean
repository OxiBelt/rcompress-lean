import RCompress.Algorithms.Reservation.ReserveLookup
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ReserveReplay

namespace Experiments.NWRoundStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "window,seeds,requests,accepted,invalid,limit,bytes,capacityChanges"
  for w in [0,1,2,3,4,7,8,16,31,64,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let plan := Joint.schedule 2 3 1 w
    let mut count := 0
    let mut ok := 0
    let mut invalid := 0
    let mut cap := 0
    let mut total := 0
    let mut grows := 0
    let tokens := [Token.lit 0,.lit 255,.copy 0 3,.copy 1 2,.copy 1 3,.copy 2 7,
        .copy 3 13,.copy 4 17,.copy 17 31,.copy w 3,.copy (w+1) 3,.copy 1 259]
    for n in [0,1,2,3,4,7,17,33] do
      let h := (List.range n).map fun j => UInt8.ofNat (7*j+13)
      let a := Buffer.start plan h
      for x in tokens do
        for y in tokens do
          let ts := [x,y]
          let size := x.size+y.size
          for budget in [0,1,x.size,size-1,size,size+1] do
            count := count+1
            match packet p a budget ts, feed p (LZ.start p h budget) ts with
            | .error e,.error f =>
              unless e == f do throw <| IO.userError "fault"
              if e == .invalid then invalid := invalid+1 else cap := cap+1
            | .ok (xs,b,left),.ok (ys,q) =>
              unless xs == ys && b.ring.retained == q.history && left == q.left &&
                  b.control.bill == atDemand (min w (n+xs.length)) plan do
                throw <| IO.userError "observations"
              ok := ok+1
              total := total+xs.length
              if b.ring.cells.size != a.ring.cells.size then grows := grows+1
            | _,_ => throw <| IO.userError "status"
    IO.println s!"{w},8,{count},{ok},{invalid},{cap},{total},{grows}"

end Experiments.NWRoundStudy
