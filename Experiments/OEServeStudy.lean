import RCompress.Formats.Container.Rolling.ExactPortion
import RCompress.Experiments.Interrupt

namespace Experiments.OEServeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "case,size,cuts,requests,complete,refused,fetched,queued"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let src := Brotli.ordinary std
  let w : Brotli.Window := ⟨10,false⟩
  let old := (List.range 4096).map fun i => UInt8.ofNat (i*37+3)
  let blob := Brotli.Rolling.Echo.begin w old
  for (tag,wire) in [("coded",Experiments.Interrupt.five),("raw",blob),("closed",blob++[3])] do
    let mut tests := 0
    let mut accept := 0
    let mut amount := 0
    let mut kept := 0
    for i in [0,1,wire.length/2,wire.length-1,wire.length] do
      let input := wire.take i
      let a := start .powers 5000 std.context src false
      let f := Brotli.Growth.Study.receive a.flow input
      let r := (Brotli.Resume.start std.context src false).feed 5000 input
      for count in [0,1,2,5,37,511,1008,3088,4096,4097] do
        let (ready,q) := prepare a f count
        let got := preview f 0 count ready
        unless got == r.release 0 count && q.view == portion r.stage.buffer.toList count
            (Container.Rolling.after f.state) do throw <| IO.userError "serve"
        if got.isSome then accept := accept+1
        amount := amount+(gather f 0 count).length
        kept := kept+q.view.length
        tests := tests+1
    IO.println s!"{tag},{wire.length},5,{tests},{accept},{tests-accept},{amount},{kept}"

end Experiments.OEServeStudy
