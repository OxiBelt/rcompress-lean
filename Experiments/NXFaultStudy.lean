import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ScheduledOutcome

namespace Experiments.NXFaultStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,credit,controls,emitted,invalid,limit,changed"
  for w in [0,1,2,3,7,8,31,63,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let plan := Joint.schedule 2 3 1 w
    for credit in [0,1,2,3,7,8,16,32,127,257,258,259,512] do
      let mut n := 0
      let mut emit := 0
      let mut invalid := 0
      let mut maxed := 0
      let mut flips := 0
      for prior in [0,1,2,3,7,8,31] do
        let h := (List.range prior).map fun j => UInt8.ofNat j
        let a := Buffer.start plan h
        for d in [0,1,2,3,7,w,w+1,prior+1,prior+2] do
          for k in [0,2,3,7,31,258,259] do
            let ts := [Token.lit 67,.copy d k,.lit 73]
            let got := Batch.decode p a credit ts
            match Batch.observe got, feed p (LZ.start p h credit) ts with
            | .error e,.error f =>
              unless e == f do throw <| IO.userError "code"
              if e == .invalid then invalid := invalid+1 else maxed := maxed+1
            | .ok x,.ok y =>
              unless x == y do throw <| IO.userError "result"
              emit := emit+1
              let .ok (out,b,_) := got | throw <| IO.userError "history"
              if b.ring != (Buffer.load a out).ring then flips := flips+1
            | _,_ => throw <| IO.userError "status"
            n := n+1
      IO.println s!"{w},{credit},{n},{emit},{invalid},{maxed},{flips}"

end Experiments.NXFaultStudy
