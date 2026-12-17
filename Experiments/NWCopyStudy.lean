import RCompress.Core.RingCommit
import RCompress.Algorithms.Reservation.ScatterRestore

namespace Experiments.NWCopyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "old,orientations,copies,retainedChecks,paddingChecks,outputSlots"
  for old in [0,1,2,3,4,5,7,8,15,16,31,32,63,64,127,128,257] do
    let mut n := 0
    let mut live := 0
    let mut zeroed := 0
    let mut slots := 0
    let xs := (List.range old).map fun i => UInt8.ofNat (i*139+7)
    for turn in [0:old+1] do
      let src := (Ring.create old).load (List.replicate turn 91 ++ xs)
      for y in [old+1,old+2,old*2+1,old*3+1] do
        let dst := Buffer.resize src y
        unless dst.cells.size == y && dst.used == old && dst.cursor == old &&
            dst.retained == xs do throw <| IO.userError "widen"
        for d in [1:old+1] do
          unless dst.read d == src.read d do throw <| IO.userError "read"
          live := live+1
        for j in [old:y] do
          unless dst.cells[j]? == some 0 do throw <| IO.userError "padding"
          zeroed := zeroed+1
        slots := slots+y
        n := n+1
    IO.println s!"{old},{old+1},{n},{live},{zeroed},{slots}"

end Experiments.NWCopyStudy
