import RCompress.Algorithms.Reservation.CompactLogs

namespace Experiments.OCRecordStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "bits,n,steps,live,full,short,elided,exact"
  let some std := standard | throw <| IO.userError "standard"
  for bits in [10,11,12] do
    let w : Window := ⟨bits,false⟩
    let cap := w.size
    for n in [1,cap-1,cap,cap+1,cap*3+17] do
      let part := fun i =>
        let h := if i == 0 then w.wire else []
        Wire.pack (h ++ rawBlock h.length (List.replicate n (UInt8.ofNat (i+19))))
      let parts := ((List.range 3).map part) ++ [Wire.pack Brotli.stop]
      let mut steps := 0
      let mut live := 0
      let mut old := 0
      let mut small := 0
      for pol in policies do
        let q : Settings := ⟨pol,3*n⟩
        let mut f := Growth.begin q std.context (ordinary std) false
        for packet in parts do
          let a := Growth.Study.receive f packet
          let b := Trim.drain a
          let prior := actual a.state b.state
          let cost := Trim.count a.state b.state
          unless cost == (Trim.price q (observed a)).writes && cost ≤ prior.writes do
            throw <| IO.userError "prediction"
          if let .live _ := phase a.state then live := live+1
          old := old+prior.writes
          small := small+cost
          f := b
          steps := steps+1
        unless f.finish do throw <| IO.userError "final"
      IO.println s!"{bits},{n},{steps},{live},{old},{small},{old-small},{steps}"

end Experiments.OCRecordStudy
