import RCompress.Algorithms.Reservation.GrowthReport
import RCompress.Experiments.Interrupt
import RCompress.Experiments.Shared

namespace Experiments.OBSessionStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "source,output,input,tests,rows,success,terminal,emptyRing"
  let some std := standard | throw <| IO.userError "standard"
  let files := Experiments.SharedVectors.custom
  let dict := files.compile std
  let src := ordinary std
  for (name,source,ext,wire,n) in [("coded",src,false,Experiments.Interrupt.five,5),
      ("word",dict,true,Shared.One.emit 6 1 4,6),("invalid",src,false,[255],0),
      ("stored",src,false,store (List.replicate 127 42),127)] do
    let mut tests := 0
    let mut eventsCount := 0
    let mut success := 0
    let mut final := 0
    let mut empty := 0
    for k in [0,n-1,n,n+1] do
      for pol in policies do
        let q : Settings := ⟨pol,k⟩
        for parts in [[wire],wire.map (fun x => [x]),[wire.take 2,[],wire.drop 2,[]],[wire,[0]],[]] do
          let observedRun := meter q std.context source ext parts
          unless observedRun.output.map Array.toList == Growth.decode q std.context source ext parts &&
              observedRun.rows == Growth.Study.log q std.context source ext parts do
            throw <| IO.userError "instrumentation"
          tests := tests+1
          eventsCount := eventsCount+observedRun.rows.length
          if observedRun.output.isSome then success := success+1
          if let .done .. := observedRun.flow.state then
            final := final+1
            unless observedRun.flow.state.stored.tape.base.cells.isEmpty do
              throw <| IO.userError "terminal allocation"
            empty := empty+1
    IO.println s!"{name},{n},{wire.length},{tests},{eventsCount},{success},{final},{empty}"

end Experiments.OBSessionStudy
