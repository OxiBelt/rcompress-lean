import RCompress.Algorithms.Reservation.CompactDrain

namespace Experiments.OCDrainStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "bits,block,transfers,stableOversize,physical,controls,finished"
  let some std := standard | throw <| IO.userError "standard"
  for bits in [10,11,16] do
    let w : Window := ⟨bits,false⟩
    for n in [1,31,511,1008,1009,2048,4096,8192] do
      let body := (List.range n).map fun j => UInt8.ofNat (11*j+17)
      let part := fun i =>
        let h := if i == 0 then w.wire else []
        Wire.pack (h ++ rawBlock h.length body)
      let packets := ((List.range 4).map part) ++ [Wire.pack Brotli.stop]
      let mut checks := 0
      let mut over := 0
      let mut physical := 0
      let mut control := 0
      let mut accepted := 0
      for pol in policies do
        let mut f := Growth.begin ⟨pol,4*n⟩ std.context (ordinary std) false
        for packet in packets do
          let g := Growth.Study.receive f packet
          let a := g.drain
          let b := Trim.drain g
          unless a.state.stored == b.state.stored && a.suffix == b.suffix do
            throw <| IO.userError "ring"
          unless a.control == b.control do throw <| IO.userError "control"
          if g.out.size > b.control.bill.held && b.control.bill.held == g.control.bill.held then
            over := over+1
          checks := checks+1
          physical := physical+1
          control := control+1
          f := b
        unless f.finish && f.state.stored.size == 4*n do throw <| IO.userError "terminal"
        accepted := accepted+1
      IO.println s!"{bits},{n},{checks},{over},{physical},{control},{accepted}"

end Experiments.OCDrainStudy
