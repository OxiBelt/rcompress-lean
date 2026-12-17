import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BatchCommit

namespace Experiments.NXPushStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,kind,inputs,splits,zeroPieces,changedLayout,continuationReads"
  for w in [0,1,2,3,4,7,8,15,16,31,63,64,127,128,257,511] do
    for (label,xs) in [("online",Joint.schedule 2 3 1 w),("offline",Inverse.Binary.schedule w)] do
      let a := Buffer.create xs
      let mut queries := 0
      let mut counts := 0
      let mut physical := 0
      let mut empty := 0
      for n in [0,1,2,w/2,w-1,w,w+1,2*w+3] do
        let bytes := (Array.range n).map fun i => UInt8.ofNat (17*i+19)
        let single := Batch.push a bytes
        for cut in [0:n+1] do
          let left := Batch.push a (bytes.extract 0 cut)
          let split := Batch.push left (bytes.extract cut n)
          unless single.control == split.control && single.ring.retained == split.ring.retained do
            throw <| IO.userError "packet"
          if single.ring != split.ring then physical := physical+1
          if cut == 0 || cut == n then empty := empty+1
          for d in [0,1,2,w/2,w-1,w,w+1] do
            unless Buffer.lookup single d == Buffer.lookup split d do throw <| IO.userError "read"
            counts := counts+1
          queries := queries+1
      IO.println s!"{w},{label},8,{queries},{empty},{physical},{counts}"

end Experiments.NXPushStudy
