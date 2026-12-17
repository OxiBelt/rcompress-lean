import RCompress.Algorithms.Reservation.CompactTrace

namespace Experiments.OCShapeStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "bits,prior,n,settings,steps,reported,verified"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for bits in [10,11,12] do
    let w : Window := ⟨bits,false⟩
    let first := (List.range w.size).map fun i => UInt8.ofNat (17*i+131)
    for n in [0,1,w.size-1,w.size,w.size+1,2*w.size+3] do
      let second := List.replicate n (203 : UInt8)
      let parts := Trim.sample w first second
      let mut hits := 0
      let mut steps := 0
      let mut verified := 0
      for k in [w.size+n,1100000] do
        for p in policies do
          let q : Settings := ⟨p,k⟩
          let m := meter q std.context src false parts
          let expected := (Trim.observations w.size n).map fun e => (e,predict q e)
          unless m.rows == expected && m.output == some (first++second).toArray do
            throw <| IO.userError "family"
          steps := steps+m.rows.length
          hits := hits+1
          verified := verified+expected.length
      IO.println s!"{bits},{w.size},{n},{hits},{steps},{verified},{hits}"

end Experiments.OCShapeStudy
