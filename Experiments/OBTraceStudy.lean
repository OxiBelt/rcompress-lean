import RCompress.Algorithms.Reservation.GrowthTrace
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Store

namespace Experiments.OBTraceStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "input,bytes,streams,packets,allocated,acceptedLast,matched"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for (tag,wire) in [("stored",store (List.replicate 31 71)),("coded",Experiments.Interrupt.five),
      ("short",Experiments.Interrupt.five.dropLast),("extra",store [65]++[0]),("absent",[])] do
    let mut tests := 0
    let mut packets := 0
    let mut slots := 0
    let mut accepted := 0
    let mut agrees := 0
    for i in [0:wire.length+1] do
      let parts := [[],wire.take i,[],wire.drop i,[]]
      for k in [0,1,5,30,31] do
        let r := (Resume.start std.context src false).feed k []
        let ref := Growth.Study.events k r parts
        for pol in [Strategy.terminal,.minimax,.powers] do
          let q : Settings := ⟨pol,k⟩
          let xs := Growth.Study.log q std.context src false parts
          unless xs.length == parts.length && xs.map Prod.fst == ref &&
              xs.map Prod.snd == ref.map (predict q) do throw <| IO.userError "log"
          let final := xs.getLast?.any (fun row => row.1.accept)
          unless final == (Growth.count q std.context src false parts).isSome do
            throw <| IO.userError "acceptance"
          if final then accepted := accepted+1
          tests := tests+1
          packets := packets+parts.length
          slots := slots+(xs.map (fun row => row.2.slots)).sum
          agrees := agrees+1
    IO.println s!"{tag},{wire.length},{tests},{packets},{slots},{accepted},{agrees}"

end Experiments.OBTraceStudy
