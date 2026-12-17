import RCompress.Algorithms.Reservation.RepackCosts

namespace Experiments.NXChargeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "capacity,inputs,copies,fullOverwrite,oldReads,newReads,padding,destWrites"
  for cap in [0,1,2,3,7,8,15,16,31,64,127,257,4096,32768] do
    let mut copies := 0
    let mut full := 0
    let mut old := 0
    let mut fresh := 0
    let mut pad := 0
    let mut rows := 0
    let src := (Array.range cap).map fun i => UInt8.ofNat (i*11+3)
    for prior in [0,1,2,cap/2,cap-1,cap] do
      let s := Ring.start prior (src.toList++[33,17])
      for n in [0,1,2,3,cap/2,cap-1,cap,cap+1,cap+17] do
        let t : Tape := ⟨s,(Array.range n).map fun i => UInt8.ofNat (7*i+133)⟩
        let a := amounts t cap
        let next := repack t cap
        let expected := retain cap (s.retained++t.out.toList)
        unless next.cells.toList == expected++List.replicate a.zeros 0 &&
            a.history+a.incoming+a.zeros == cap && a.incoming ≤ n && a.history ≤ s.used do
          throw <| IO.userError "copy ledger"
        if n ≥ cap then
          unless a.history == 0 && a.zeros == 0 do throw <| IO.userError "old source"
          full := full+1
        old := old+a.history
        fresh := fresh+a.incoming
        pad := pad+a.zeros
        copies := copies+1
        rows := rows+cap
    IO.println s!"{cap},6,{copies},{full},{old},{fresh},{pad},{rows}"

end Experiments.NXChargeStudy
