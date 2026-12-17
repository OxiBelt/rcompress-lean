import RCompress.Algorithms.Reservation.HistoryStrategies
import RCompress.Algorithms.Reservation.CompactAggregate

namespace Experiments.OCTotalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation RCompress.LZ.Reservation.Compact

def run : IO Unit := do
  IO.println "cap,size,count,old,new,skipped,slots,capped,peak"
  for w in [0,1,7,31,1008,4096,32768] do
    for n in [0,1,31,511,4096,131072] do
      for count in [1,3,7] do
        let chunks := List.replicate count (Array.replicate n (33 : UInt8))
        let a := Buffer.create (Scheduled.Strategy.minimax.plan w)
        let reference := Buffer.Batch.cost a chunks
        let smaller := Compact.amount a chunks
        let limit := capped w chunks
        unless smaller.1+smaller.2 == reference.requests && smaller.1 ≤ reference.slots+limit &&
            smaller.1 ≤ chunks.length*w do throw <| IO.userError "total"
        let expected := Buffer.Batch.pushAll a chunks
        let new := chunks.foldl Compact.push a
        unless new.control == expected.control && new.ring == expected.ring do
          throw <| IO.userError "outcome"
        IO.println s!"{w},{n},{count},{reference.requests},{smaller.1},{smaller.2},{reference.slots},{limit},{reference.peak}"

end Experiments.OCTotalStudy
