import RCompress.Algorithms.Reservation.CompactExamples

namespace Experiments.OCWitnessStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "bits,prior,next,input,cuts,accepted,events,closed"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for bits in [10,11] do
    let w : Window := ⟨bits,false⟩
    let xs := List.replicate w.size (5 : UInt8)
    for k in [0,1,w.size-1,w.size,w.size+1,4096,65536,65537,131073] do
      let ys := (List.range k).map fun i => UInt8.ofNat (i+13)
      let packets := Trim.sample w xs ys
      let mut tests := 0
      let mut checked := 0
      let mut closed := 0
      for pol in policies do
        let q : Settings := ⟨pol,xs.length+ys.length⟩
        unless Trim.decode q std.context src false packets == some (xs++ys) do
          throw <| IO.userError "sample"
        let rows := Growth.Study.log q std.context src false packets
        unless rows.map (fun r => r.1.chunk) == [w.size,k,0] do
          throw <| IO.userError "boundary"
        if rows.getLast?.any (fun r => r.1.accept) then closed := closed+1
        checked := checked+rows.length
        tests := tests+1
      IO.println s!"{bits},{w.size},{k},{packets.flatten.length},{packets.length},{tests},{checked},{closed}"

end Experiments.OCWitnessStudy
