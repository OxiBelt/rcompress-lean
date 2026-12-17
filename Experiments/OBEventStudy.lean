import RCompress.Algorithms.Reservation.BoundaryEvent
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Store

namespace Experiments.OBEventStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "fixture,tests,live,closed,accepted,inactive,produced"
  let some std := standard | throw <| IO.userError "standard"
  let source := ordinary std
  for (tag,wire) in [("stored",store [24,25,26]),("coded",Experiments.Interrupt.five),
      ("badFill",[255]),("missing",[])] do
    let mut tests := 0
    let mut active := 0
    let mut closed := 0
    let mut accepted := 0
    let mut emitted := 0
    for i in [0:wire.length+1] do
      for k in [0,3,5] do
        let xs := wire.take i
        let full := (Resume.start std.context source false).feed k xs
        let expected := Growth.Study.reference 0 full
        for pol in [Strategy.terminal,.minimax,.powers] do
          let f := (Growth.begin ⟨pol,k⟩ std.context source false).feed xs
          let actual := observed f
          unless actual == expected do throw <| IO.userError "event"
          match actual.phase with
          | .unopened => pure ()
          | .live _ => active := active+1
          | .closed => closed := closed+1
          if actual.accept then accepted := accepted+1
          emitted := emitted+actual.chunk
          tests := tests+1
    IO.println s!"{tag},{tests},{active},{closed},{accepted},{tests-active-closed},{emitted}"

end Experiments.OBEventStudy
