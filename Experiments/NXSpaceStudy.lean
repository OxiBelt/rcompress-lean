import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BatchSaving

namespace Experiments.NXSpaceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "window,policy,cases,firstGrows,secondGrows,both,splitWrites,fusedWrites,saved"
  for w in [0,1,2,3,7,8,15,16,31,64,257,4096,32768] do
    for (kind,plan) in [("early",Joint.schedule 2 3 1 w),("terminal",Inverse.Binary.schedule w)] do
      let mut checks := 0
      let mut aOnly := 0
      let mut bOnly := 0
      let mut both := 0
      let mut splitCost := 0
      let mut combined := 0
      let lengths := [0,1,2,3,7,31,w/2,w-1,w,w+1,w+37]
      for prior in lengths do
        let x := atDemand (min prior w) plan
        for first in lengths do
          let y := atDemand (min (prior+first) w) plan
          for second in lengths do
            let z := atDemand (min (prior+first+second) w) plan
            let pair := Batch.work x y first+Batch.work y z second
            let one := Batch.work x z (first+second)
            unless one ≤ pair && transient x z ≤ z.peak &&
                x.writes+one ≤ z.writes+first+second do throw <| IO.userError "bill"
            if x.held < y.held then aOnly := aOnly+1
            if y.held < z.held then bOnly := bOnly+1
            if x.held < y.held && y.held < z.held then both := both+1
            splitCost := splitCost+pair
            combined := combined+one
            checks := checks+1
      IO.println s!"{w},{kind},{checks},{aOnly},{bOnly},{both},{splitCost},{combined},{splitCost-combined}"

end Experiments.NXSpaceStudy
