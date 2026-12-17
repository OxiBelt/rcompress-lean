import RCompress.Formats.Container.Rolling.ScheduledMachine
import RCompress.Experiments.Archive

namespace Experiments.OETransitionStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "input,grant,profiles,attempts,advanced,failed,live,identical"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let rich := Container.Builder.emit {} (Experiments.Box.annotated key)
  let shared := Experiments.Box.rawRepeat [65,66,67] 13
  let split := Experiments.Box.keepPair Experiments.Interrupt.five 10 2 3
  for (name,wire) in [("rich",rich),("hidden",shared),("continued",split)] do
    let some frame := Container.Frame.parse wire | throw <| IO.userError "syntax"
    for k in [0,3,5,16,55,56,4096] do
      let mut count := 0
      let mut ok := 0
      let mut failed := 0
      let mut active := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        for policy in [Container.Policy.mk {} none (fun _ => none) false false,{key := some key}] do
          let mut a : Container.Rolling.Machine := {}
          let mut b : Container.Machine := {}
          let mut credit := k
          for x in frame.entries do
            count := count+1
            match advanceItem pol policy std a credit x.offset x.chunk.value,
                Container.transition policy std b credit x.offset x.chunk.value with
            | some (u,n),some (v,m) =>
              unless n == m && u.collected == v.collected &&
                  stopped u.running == Container.stopped v.live do throw <| IO.userError "collection"
              a := u
              b := v
              credit := n
              if a.running.isSome then active := active+1
              ok := ok+1
            | none,none =>
              failed := failed+1
              break
            | _,_ => throw <| IO.userError "failure"
      IO.println s!"{name},{k},6,{count},{ok},{failed},{active},{ok+failed}"

end Experiments.OETransitionStudy
