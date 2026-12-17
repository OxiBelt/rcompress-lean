import RCompress.Formats.Container.Rolling.ArchiveCoverage
import RCompress.Experiments.Archive

namespace Experiments.OERealStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "output,claimed,policies,valid,fullPrefix,used,queued,slots,ringPlusQueue,retired"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let w : Brotli.Window := ⟨10,false⟩
  for n in [1008,1009,4096,65537] do
    let xs := (List.range n).map fun i => UInt8.ofNat (11*i+17)
    let first := Brotli.Rolling.Echo.begin w xs
    for count in [0,n/2,n-1008,n-1,n] do
      let pieces := [Experiments.Box.data .first first (.br count),
        Experiments.Box.data .last [3] (.keep (n-count))]
      let wire := Container.Frame.put 0 pieces
      let some frame := Container.Frame.parse wire | throw <| IO.userError "frame"
      let mut passed := 0
      let mut used := 0
      let mut queued := 0
      let mut held := 0
      let mut closed := 0
      for policy in [Strategy.terminal,.minimax,.powers] do
        let some (state,left) := (frame.entries.take 1).foldlM (step policy {} std) ({},n) |
          throw <| IO.userError "first"
        let some session := state.running | throw <| IO.userError "channel"
        let a := session.reader
        unless a.held ≤ left && a.held+a.used == max (n-count) a.used &&
            a.resident ≤ 2*a.used && a.flow.out.isEmpty && left == n-count do
          throw <| IO.userError "bound"
        let some (file,0) := Container.Rolling.decode policy {} std n wire.length
            [wire.take 3,[],wire.drop 3] | throw <| IO.userError "archive"
        unless file.visible == [xs] do throw <| IO.userError "output"
        let some (doneState,_) := frame.entries.foldlM (step policy {} std) ({},n) |
          throw <| IO.userError "run"
        if let some active := doneState.running then
          unless active.reader.closed && active.reader.held == 0 && active.reader.resident == 0 do
            throw <| IO.userError "retire"
          closed := closed+1
        used := a.used
        queued := a.held
        held := max held a.resident
        passed := passed+1
      IO.println s!"{n},{count},3,{passed},{n},{used},{queued},{held},{held+queued},{closed}"

end Experiments.OERealStudy
