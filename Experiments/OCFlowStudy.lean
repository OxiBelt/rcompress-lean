import RCompress.Algorithms.Reservation.CompactFeed
import RCompress.Spec.EchoCut

namespace Experiments.OCFlowStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "bits,extra,output,checks,short,invalid,echoLength"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for bits in [10,11,12] do
    let w : Window := ⟨bits,false⟩
    let n := w.size
    let old := List.replicate n (33 : UInt8)
    let first := Echo.begin w old
    for extra in [0,1,3,n,n+1] do
      let xs := (List.range (n+extra)).map fun i => UInt8.ofNat (17*i+i/31)
      let second := Wire.pack (rawBlock 0 xs)
      let last := Echo.again n
      let expected := old ++ xs ++ xs.drop extra
      let k := expected.length
      let mut hits := 0
      let mut low := 0
      let mut bad := 0
      for p in policies do
        let run := fun m parts =>
          Trim.consume ⟨p,m⟩ std.context src false (fun a out => a++out) (#[] : LZ.Buffer) parts
        for parts in [[first,second,last],[first,[],second,[],last],[first++second,last]] do
          unless run k parts == some expected.toArray do throw <| IO.userError "reentry"
          hits := hits+1
          unless (run (k-1) parts).isNone do throw <| IO.userError "credit"
          low := low+1
          unless (run k (parts++[[0]])).isNone do throw <| IO.userError "trailing"
          bad := bad+1
      IO.println s!"{bits},{extra},{k},{hits},{low},{bad},{n}"

end Experiments.OCFlowStudy
