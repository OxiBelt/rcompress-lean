import RCompress.Algorithms.Reservation.SliceCharge

namespace Experiments.NRChargeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "stride,tests,unaligned,loadsCharged,counts,boundaryCrossings"
  let b : Words := (Array.range 64).map fun i => UInt64.ofNat (i*1537+903)
  for k in [1,2,3,7,15,31,63,64,65,127,128,257,511,512] do
    let mut tests := 0
    let mut reuse := 0
    let mut loaded := 0
    let mut charged := 0
    let mut full := 0
    for x in [k:k+256] do
      let take := Wide.width x k
      let a := Wide.begin b x
      let z := Wide.fetch b x a
      unless z.loads+(x-take)/64 == a.loads+x/64 && z.counts == a.counts+1 &&
          hits b (x-k) k == hits b (x-k) (k-take) + hits b (x-take) take do
        throw <| IO.userError "invoice"
      tests := tests+1
      if x%64 != 0 then reuse := reuse+1
      loaded := loaded+z.loads-a.loads
      charged := charged+Wide.blocks x k
      full := full+(x/64-(x-k)/64)
    IO.println s!"{k},{tests},{reuse},{loaded},{charged},{full}"

end Experiments.NRChargeStudy
