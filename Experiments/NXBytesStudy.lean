import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BatchAgreement

namespace Experiments.NXBytesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,bytes,packetSize,packets,history,capacity,nominal,probes,empty"
  for w in [0,1,7,31,32,127,257,511,4096,32768] do
    let n := w*2+37
    let data := (Array.range n).map fun j => UInt8.ofNat (j*137+j/7+3)
    let h := Buffer.create (Joint.schedule 2 3 1 w)
    let base := Buffer.load h data.toList
    for width in [1,3,7,31,64,511,4096,65536] do
      let total := (n+width-1)/width
      let packets := (List.range total).map fun i =>
        data.extract (i*width) ((i+1)*width)
      let all := #[]::packets++[#[]]
      let a := pushAll h all
      unless flatten all == data.toList && a.control == base.control &&
          a.ring.used == base.ring.used && a.ring.retained == base.ring.retained do
        throw <| IO.userError "observations"
      for i in [0:w+2] do
        unless Buffer.lookup a i == Buffer.lookup base i do throw <| IO.userError "lookup"
      IO.println s!"{w},{n},{width},{all.length},{a.ring.used},{a.ring.cells.size},{a.control.bill.writes},{w+2},2"

end Experiments.NXBytesStudy
