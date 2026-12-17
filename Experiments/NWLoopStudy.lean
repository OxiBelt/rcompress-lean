import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.ReserveStream

namespace Experiments.NWLoopStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,plans,bytes,splits,invoices,finalCapacity"
  for w in [0,1,2,3,4,7,8,15,16,31,32,63,127,257,511] do
    let ys := (List.range (2*w+7)).map fun i => UInt8.ofNat (7*i+3*i/11+1)
    let plans := [Inverse.Binary.schedule w,Joint.schedule 2 3 1 w,doubling w]
    let mut tests := 0
    let mut checked := 0
    for xs in plans do
      let state := Buffer.start xs ys
      for k in [0:ys.length+1] do
        let a := Buffer.start xs (ys.take k)
        let b := Buffer.load a (ys.drop k)
        unless b.ring == state.ring && b.control == state.control do throw <| IO.userError "split"
        unless a.control.bill == atDemand (min k w) xs && a.ring.used == min k w do
          throw <| IO.userError "issued"
        tests := tests+1
        checked := checked+1
    IO.println s!"{w},{plans.length},{ys.length},{tests},{checked},{w}"

end Experiments.NWLoopStudy
