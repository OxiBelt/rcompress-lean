import RCompress.Algorithms.Reservation.GrowthLoop
import RCompress.Spec.EchoCut
import RCompress.Experiments.Interrupt

namespace Experiments.OBFastStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "fixture,bytes,budgets,feeds,observed,bank,suffix,controls"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let a := Echo.begin ⟨10,false⟩ (List.replicate 257 88)
  let b := Echo.again 257
  for (tag,wire) in [("long",a++b),("short",a++b.dropLast),("trailing",a++b++[0]),
      ("literal",Experiments.Interrupt.five),("invalid",[255])] do
    let mut calls := 0
    let mut records := 0
    let mut banks := 0
    let mut unread := 0
    let mut control := 0
    for k in [0,4,5,257,513,514,2048] do
      for pol in policies do
        let q : Settings := ⟨pol,k⟩
        for i in [0,1,2,a.length-1,a.length,a.length+1,wire.length] do
          let mut f := Growth.begin q std.context src false
          for input in [wire.take i,[],wire.drop i] do
            let ref := f.feed input
            let fast := Growth.Study.receive f input
            unless observed fast == observed ref do throw <| IO.userError "observed"
            records := records+1
            unless fast.state.stored == ref.state.stored do throw <| IO.userError "bank"
            banks := banks+1
            unless fast.suffix == ref.suffix do throw <| IO.userError "bits"
            unread := unread+1
            unless fast.control == ref.control do throw <| IO.userError "controller"
            control := control+1
            f := fast.drain
            calls := calls+1
    IO.println s!"{tag},{wire.length},7,{calls},{records},{banks},{unread},{control}"

end Experiments.OBFastStudy
