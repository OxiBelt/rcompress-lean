import RCompress.Formats.Container.Rolling.TransferLedger
import RCompress.Experiments.Archive

namespace Experiments.OEFeeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "case,steps,contentBytes,extracted,turns,maxQueue,checks"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let key := Highway.packet (List.range 32 |>.map UInt8.ofNat)
  let policy : Container.Policy := {key := some key}
  let rich := Container.Builder.emit {} (Experiments.Box.annotated key)
  let sample := Experiments.Interrupt.five
  let data := Brotli.store (List.replicate 512 74)
  let hidden := Experiments.Box.rawRepeat [4,9,5] 65536
  for (name,wire) in [("rich",rich),("early",Experiments.Box.keepPair sample 10 2 3),
      ("pending",Experiments.Box.keepPair data data.length 0 512),("hidden",hidden)] do
    let some f := Container.Frame.parse wire | throw <| IO.userError "framing"
    let mut count := 0
    let mut reads := 0
    let mut turns := 0
    let mut cap := 0
    for pol in [Strategy.terminal,.minimax,.powers] do
      let mut current : Status := ({},500000)
      for x in f.entries do
        let (r,t) := fee pol policy std current x.offset x.chunk.value
        let some next := step pol policy std current x | throw <| IO.userError s!"step {name}"
        unless r+debt current.1.running ≤ x.chunk.value.declared + debt next.1.running &&
            t+rear next.1.running ≤ r+rear current.1.running do throw <| IO.userError "inequality"
        reads := reads+r
        turns := turns+t
        cap := max cap (debt next.1.running)
        current := next
        count := count+1
      unless stopped current.1.running do throw <| IO.userError "closure"
    IO.println s!"{name},{f.entries.length},{Container.declared f.entries},{reads},{turns},{cap},{count}"

end Experiments.OEFeeStudy
