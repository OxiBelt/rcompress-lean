import RCompress.Algorithms.Reservation.CanterburyPlans
import RCompress.Algorithms.Reservation.CompactPrices

namespace Experiments.OCDeltaStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "length,width,results,original,shortened,saved,strict,matched"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [7,257,1008,1009,4000] do
    let part := fun i =>
      let h := if i == 0 then Window.wire ⟨10,false⟩ else []
      Wire.pack (h ++ rawBlock h.length (List.replicate n 117))
    let wire := ((List.range 4).flatMap part) ++ Wire.pack Brotli.stop
    for width in [n+4,2*n+8,wire.length] do
      let packets := Growth.Study.packets width wire
      let mut old := 0
      let mut new := 0
      let mut omitCount := 0
      let mut fewer := 0
      let mut checks := 0
      for k in [n-1,4*n,1100000] do
        for pol in policies do
          let q : Settings := ⟨pol,k⟩
          let m := meter q std.context src false packets
          let baseline := (aggregate m.rows).writes
          let requested := Trim.writes (Growth.begin q std.context src false) packets
          let skipped := Trim.avoided m.rows
          unless requested+skipped == baseline do throw <| IO.userError "charge"
          old := old+baseline
          new := new+requested
          omitCount := omitCount+skipped
          if skipped > 0 then fewer := fewer+1
          checks := checks+1
      IO.println s!"{n},{width},{checks},{old},{new},{omitCount},{fewer},{checks}"

end Experiments.OCDeltaStudy
