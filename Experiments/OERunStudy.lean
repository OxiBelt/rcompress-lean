import RCompress.Formats.Container.Rolling.RollingArchive
import RCompress.Experiments.Archive

namespace Experiments.OERunStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "shape,items,policies,budgets,attempts,successful,refused,matched"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let src := Experiments.Interrupt.five
  for (tag,wire) in [("rich",Container.Builder.emit {} (Experiments.Box.annotated key)),
      ("hidden",Experiments.Box.rawRepeat [65,66,67] 13),("keep",Experiments.Box.keepPair src 10 2 3),
      ("siblings",Experiments.Box.keepPair src 10 2 3 true),
      ("early",Experiments.Box.keepPair src 10 3 2),("end",Experiments.Box.keepPair src 10 2 2)] do
    let some frame := Container.Frame.parse wire | throw <| IO.userError "frame"
    let mut casesCount := 0
    let mut success := 0
    for k in [0,1,4,5,16,55,56,128] do
      for cfg in [Container.Policy.mk {} none (fun _ => none) false false,{key := some key},
          {key := some (Highway.packet (List.replicate 32 0))}] do
        let original := (Container.Stream.Extraction.reader cfg std k).process frame
        for pol in [Strategy.terminal,.minimax,.powers] do
          let current := (reader pol cfg std k).process frame
          unless current == original do throw <| IO.userError "result"
          if current.isSome then success := success+1
          casesCount := casesCount+1
    IO.println s!"{tag},{frame.entries.length},9,8,{casesCount},{success},{casesCount-success},{casesCount}"

end Experiments.OERunStudy
