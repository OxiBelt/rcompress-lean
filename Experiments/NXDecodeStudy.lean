import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ScheduledPacket

namespace Experiments.NXDecodeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,pairs,accepted,invalid,insufficient,outputBytes,failedAfterLiteral,layoutChanges"
  for w in [0,1,2,3,4,7,8,15,31,32,63,64,127,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut count := 0
    let mut bad := 0
    let mut stop := 0
    let mut bytes := 0
    let mut changed := 0
    let mut after := 0
    let toks := [Token.lit 3,.lit 95,.copy 1 0,.copy 0 3,.copy 1 3,.copy 1 17,
        .copy 2 4,.copy 3 19,.copy 7 11,.copy w 7,.copy (w+1) 3,.copy 1 259]
    for n in [0,1,2,3,7,13,31] do
      let a := Buffer.start (Inverse.Binary.schedule w)
        ((List.range n).map fun k => UInt8.ofNat (k*139+5))
      for x in toks do
        for y in toks do
          let total := x.size+y.size
          for credit in [0,1,x.size,total-1,total,total+5] do
            count := count+1
            match Batch.decode p a credit [x,y],Buffer.packet p a credit [x,y] with
            | .error e,.error f =>
              unless e == f do throw <| IO.userError "fault"
              if e == .invalid then bad := bad+1 else stop := stop+1
              if x == .lit 3 && credit > 0 then after := after+1
            | .ok (xs,b,left),.ok (ys,c,k) =>
              unless xs == ys && left == k && b.control == c.control &&
                  b.ring.retained == c.ring.retained do throw <| IO.userError "bytes"
              if b.ring != c.ring then changed := changed+1
              bytes := bytes+xs.length
            | _,_ => throw <| IO.userError "outcome"
    IO.println s!"{w},{count},{count-bad-stop},{bad},{stop},{bytes},{after},{changed}"

end Experiments.NXDecodeStudy
