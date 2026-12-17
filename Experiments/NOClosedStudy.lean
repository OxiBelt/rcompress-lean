import RCompress.Algorithms.Reservation.PowerSchedule

namespace Experiments.NOClosedStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "bits,limit,events,queries,first,middle,last,rejected"
  for k in [1,2,3,4,7,12,15,16,20,23,24,31,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^k+1,2^k+2^(k/2)-1,2^(k+1)-2] do
      let xs := forward 2 3 1 v
      let mut bad := 0
      for i in [0:xs.length+3] do
        let ans := Binary.event v i
        unless ans == xs[i]? do throw <| IO.userError "lookup"
        if ans.isNone then bad := bad+1
      let atIndex := fun i => (Binary.event v i).getD 0
      IO.println s!"{k},{v},{xs.length},{xs.length+3},{atIndex 0},{atIndex (xs.length/2)},{atIndex (xs.length-1)},{bad}"

end Experiments.NOClosedStudy
