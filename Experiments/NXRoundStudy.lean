import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ScheduledCuts

namespace Experiments.NXRoundStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "window,tests,bytes,historyBytes,followups,extraCredit,verifiedFaults"
  for w in [0,1,2,3,4,7,8,16,31,64,128,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut count := 0
    let mut total := 0
    let mut follow := 0
    let mut stored := 0
    let mut invalid := 0
    for d in [1,2,3,4,7,15,31,64] do
      let size := min d w
      let h := (List.range d).map fun i => UInt8.ofNat (i*23+1)
      let a := Buffer.start (Joint.schedule 2 3 1 w) h
      let token := if size == 0 then Token.lit 15 else .copy size 17
      let ts := [token,Token.lit 91,token,Token.lit 73,token]
      let .ok (expected,reference) := feed p (LZ.start p h 80) ts |
        throw <| IO.userError "source"
      for i in [0:ts.length+1] do
        for j in [i:ts.length+1] do
          let chunks := [ts.take i,[],(ts.drop i).take (j-i),ts.drop j]
          let .ok (xs,b,left) := Batch.sequence p a 80 chunks | throw <| IO.userError "decode"
          unless xs == expected && left == reference.left && b.ring.retained == reference.history do
            throw <| IO.userError "stream"
          stored := stored+b.ring.used
          count := count+1
          total := total+xs.length
          for later in [token,.copy 1 3,.copy d 7,.copy (w+1) 3,.copy 0 4,.copy 1 259] do
            match Batch.observe (Batch.decode p b left [later]), feed p reference [later] with
            | .ok x,.ok y => unless x == y do throw <| IO.userError "continuation"
            | .error e,.error f =>
              unless e == f do throw <| IO.userError "fault"
              invalid := invalid+1
            | _,_ => throw <| IO.userError "status"
            follow := follow+1
    IO.println s!"{w},{count},{total},{stored},{follow},{80*count-total},{invalid}"

end Experiments.NXRoundStudy
