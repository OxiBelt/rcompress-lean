import RCompress.Algorithms.Reservation.GrowingPackets
import RCompress.Spec.EchoCut

namespace Experiments.OASplitStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "bits,n,cuts,trials,counts,orders,lateRejected,short"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let step := fun (a : Nat) (x : UInt8) => (a*257+x.toNat+1)%65521
  for (bits,n) in [(10,2),(10,5),(10,31),(10,1008),(11,2032),(17,4096)] do
    let xs := (List.range n).map fun i => UInt8.ofNat (i*37+i/17+1)
    let a := Echo.begin ⟨bits,false⟩ xs
    let b := Echo.again n
    let wire := a++b
    let points := [0,1,2,a.length-1,a.length,a.length+1,wire.length-1,wire.length]
    let mut tests := 0
    let mut counts := 0
    let mut orders := 0
    let mut late := 0
    let mut short := 0
    for cut in points do
      let parts := [wire.take cut,[],wire.drop cut]
      for pol in [Strategy.terminal,.minimax,.powers] do
        let q : Settings := ⟨pol,n+n⟩
        let length := consume q std.context src false (fun a chunk => a+chunk.size) 0 parts
        unless length == some (n+n) do throw <| IO.userError "count"
        counts := counts+1
        let run := fun s packets =>
          consume s std.context src false (fun a chunk => chunk.foldl step a) 7 packets
        unless run q parts == some ((xs++xs).foldl step 7) do throw <| IO.userError "order"
        orders := orders+1
        unless (run q (parts++[[0]])).isNone do throw <| IO.userError "late"
        late := late+1
        unless (run ⟨pol,n+n-1⟩ parts).isNone do throw <| IO.userError "short"
        short := short+1
        tests := tests+1
    IO.println s!"{bits},{n},{points.length},{tests},{counts},{orders},{late},{short}"

end Experiments.OASplitStudy
