import RCompress.Formats.Container.Rolling.EarlyPreview
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Store

namespace Experiments.OEPeekStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "input,wire,cuts,requests,success,early,zeroEarly,refused"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let src := Brotli.ordinary std
  let raw := Brotli.store (List.range 13 |>.map UInt8.ofNat)
  for (tag,wire) in [("raw",raw),("coded",Experiments.Interrupt.five)] do
    let mut casesCount := 0
    let mut valid := 0
    let mut early := 0
    let mut emptyPreview := 0
    for i in [0:wire.length+1] do
      let input := wire.take i
      let ref := (Brotli.Resume.start std.context src false).feed 16 input
      let f := (Brotli.Growth.begin ⟨.terminal,16⟩ std.context src false).feed input
      for start in [0:17] do
        for n in [0:17-start] do
          let data := portion ref.stage.buffer.toList start (start+n)
          let answer := preview f start n data
          unless answer == ref.release start n do throw <| IO.userError "preview"
          if answer.isSome then
            valid := valid+1
            if start+n > ref.stage.produced then
              early := early+1
              if n == 0 then emptyPreview := emptyPreview+1
          casesCount := casesCount+1
    IO.println s!"{tag},{wire.length},{wire.length+1},{casesCount},{valid},{early},{emptyPreview},{casesCount-valid}"

end Experiments.OEPeekStudy
