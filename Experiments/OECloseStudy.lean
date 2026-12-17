import RCompress.Formats.Container.Rolling.ChannelEnd
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Store

namespace Experiments.OECloseStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "case,output,queries,accepted,pending,finished,extraRefused"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let src := Brotli.ordinary std
  for (label,n,wire) in [("raw",17,Brotli.store (List.replicate 17 66)),
      ("coded",5,Experiments.Interrupt.five),("illegal",0,[255]),("empty",0,Brotli.store [])] do
    let mut count := 0
    let mut accepts := 0
    let mut openCount := 0
    let mut closes := 0
    let mut bad := 0
    for claim in [0:n+2] do
      for p in [Strategy.terminal,.minimax,.powers] do
        let a := start p n std.context src false
        let b := Container.Channel.init std.context src false
        count := count+1
        match advance a wire claim,Container.Channel.advance n b wire claim with
        | none,none => pure ()
        | some (x,out),some (y,bytes) =>
          unless x.closed == y.closed && out == bytes do throw <| IO.userError "close"
          accepts := accepts+1
          if !x.closed && x.flow.finish then openCount := openCount+1
          let some (z,_) := advance x [] (n-claim) | throw <| IO.userError "release"
          if label != "illegal" then
            unless z.closed do throw <| IO.userError "paid"
            closes := closes+1
          else if z.closed then throw <| IO.userError "padding"
          let some (late,_) := advance z [0] 0 | throw <| IO.userError "extra step"
          unless !late.closed do throw <| IO.userError "extra byte"
          bad := bad+1
        | _,_ => throw <| IO.userError "refusal"
    IO.println s!"{label},{n},{count},{accepts},{openCount},{closes},{bad}"

end Experiments.OECloseStudy
