import RCompress.Formats.Container.Rolling.LiveUnion

namespace Experiments.OESpaceStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,claim,debt,used,queued,logical,fullPrefix,separate,checks"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let src := Brotli.ordinary std
  let w : Brotli.Window := ⟨10,false⟩
  for n in [1,7,511,1008,1009,4096,65537] do
    let input := Brotli.Rolling.Echo.begin w (List.replicate n 55)
    for sent in [0,n/4,n/2,n-1008,n-1,n] do
      let mut tests := 0
      let mut last := 0
      let mut used := 0
      for p in [Strategy.terminal,.minimax,.powers] do
        let some (a,bytes) := advance (start p n std.context src false) input sent |
          throw <| IO.userError "partial"
        unless bytes.length == sent && a.used == min w.size n &&
            a.held == n-a.used-sent && a.held+a.used == max (n-sent) a.used &&
            a.held+a.resident ≤ max (n-sent) a.used + a.used do
          throw <| IO.userError "space"
        let some (b,rest) := advance a [3] (n-sent) | throw <| IO.userError "finish"
        unless b.closed && b.held == 0 && b.resident == 0 && rest.length == n-sent do
          throw <| IO.userError "debt"
        tests := tests+1
        last := a.held
        used := a.used
      IO.println s!"{n},{sent},{n-sent},{used},{last},{last+used},{n},{n-sent+used},{tests}"

end Experiments.OESpaceStudy
