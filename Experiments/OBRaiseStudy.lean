import RCompress.Algorithms.Reservation.PrefixAllowance
import RCompress.Formats.Brotli.Store
import RCompress.Experiments.Interrupt

namespace Experiments.OBRaiseStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "fixture,length,partitions,legalLimits,identical,shortChanged,bothFailedDifferent"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let ref := Resume.start std.context src false
  for (tag,wire,n) in [("single",store [7],1),("coded",Experiments.Interrupt.five,5),
      ("raw",store [2,4,6,8,10,12,14],7)] do
    let mut trials := 0
    let mut ok := 0
    let mut different := 0
    let mut refused := 0
    for i in [0:wire.length+1] do
      let parts := [wire.take i,[],wire.drop i]
      let raw := Growth.Study.events n ref parts
      for k in [n,n+1,65520,2^30] do
        unless Growth.Study.events k ref parts == raw do throw <| IO.userError "fit"
        trials := trials+1
        ok := ok+1
      if Growth.Study.events (n-1) ref parts != raw then different := different+1
      let bad := parts++[[0]]
      unless (ref.chunks n bad).finish.isNone && (ref.chunks (n-1) bad).finish.isNone do
        throw <| IO.userError "invalid"
      if Growth.Study.events n ref bad != Growth.Study.events (n-1) ref bad then
        refused := refused+1
    IO.println s!"{tag},{n},{wire.length+1},{trials},{ok},{different},{refused}"

end Experiments.OBRaiseStudy
