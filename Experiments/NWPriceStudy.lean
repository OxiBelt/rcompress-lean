import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ReservePrice

namespace Experiments.NWPriceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "window,inputs,policies,successful,checkedReads,copies,retained,unusedSlots"
  for w in [0,1,2,3,4,7,8,15,32,63,128,257,32768] do
    let p : Limits := ⟨w,3,258⟩
    let mut accepted := 0
    let mut count := 0
    let mut read := 0
    let mut saved := 0
    let mut spare := 0
    let mut copies := 0
    let plans := [Joint.schedule 2 3 1 w,Inverse.Binary.schedule w,doubling w]
    for d in [0,1,2,3,4,7,16,31,64,128,257] do
      let h := (List.range d).map fun i => UInt8.ofNat (11*i+7)
      for n in [3,4,7,8,31,128,258] do
        count := count+1
        let extra := if d ≤ w && 0 < d then scalar h d n else [91]
        let token := if d ≤ w && 0 < d then Token.copy d n else .lit 91
        if extra.length > 1 then copies := copies+1
        let expected := h++extra
        for xs in plans do
          let .ok (out,b,k) := packet p (Buffer.start xs h) (n+7) [token] |
            throw <| IO.userError "execution"
          unless out == extra && k+out.length == n+7 && b.ring.retained == retain w expected &&
              b.ring.cells.size ≤ w do throw <| IO.userError "contract"
          for i in [0:min w expected.length+2] do
            let answer := if i == 0 || i > w || i > expected.length then none else expected[expected.length-i]?
            unless Buffer.lookup b i == answer do throw <| IO.userError "out of range"
            read := read+1
          accepted := accepted+1
          saved := saved+b.ring.used
          spare := spare+(b.ring.cells.size-b.ring.used)
    IO.println s!"{w},{count},{plans.length},{accepted},{read},{copies},{saved},{spare}"

end Experiments.NWPriceStudy
