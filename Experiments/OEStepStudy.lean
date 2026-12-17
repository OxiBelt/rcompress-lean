import RCompress.Formats.Container.Rolling.KeepDelivery
import RCompress.Experiments.Interrupt

namespace Experiments.OEStepStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "name,bytes,transactions,advanced,refusals,ahead,behind,queued"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let src := Brotli.ordinary std
  let x := Experiments.Interrupt.five
  let raw := Brotli.store (List.replicate 31 33)
  let pre := Brotli.Rolling.Echo.begin ⟨10,false⟩ (List.replicate 4000 98)
  for (tag,wire,cut,n) in [("coded",x,10,5),("stored",raw,11,31),("long",pre++[3],pre.length,4000)] do
    let mut scenarios := 0
    let mut passed := 0
    let mut failed := 0
    let mut early := 0
    let mut behind := 0
    let mut stored := 0
    for k in [0,n-1,n,n+1] do
      for claim in [0,1,2,3,n/2,n,n+1] do
        for pol in [Strategy.terminal,.minimax,.powers] do
          let mut a := start pol k std.context src false
          let mut b := Container.Channel.init std.context src false
          for (bytes,count) in [(wire.take cut,claim),([],0),(wire.drop cut,n-claim),([],0)] do
            match advance a bytes count,Container.Channel.advance k b bytes count with
            | some (r,data),some (s,out) =>
              unless data == out && data.length == count && r.claimed == s.sent &&
                  r.flow.state.stored.size == s.cursor.stage.produced && r.flow.suffix == s.cursor.suffix do
                throw <| IO.userError "step"
              a := r
              b := s
              if r.claimed > r.flow.state.stored.size then early := early+1
              if r.claimed < r.flow.state.stored.size then behind := behind+1
              stored := stored+r.pending.view.length
              passed := passed+1
            | none,none =>
              failed := failed+1
              break
            | _,_ => throw <| IO.userError "refusal"
          scenarios := scenarios+1
    IO.println s!"{tag},{wire.length},{scenarios},{passed},{failed},{early},{behind},{stored}"

end Experiments.OEStepStudy
