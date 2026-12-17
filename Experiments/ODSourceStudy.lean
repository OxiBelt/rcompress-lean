import RCompress.Algorithms.Reservation.GrowthVectors
import RCompress.Algorithms.Reservation.TokenReport

namespace Experiments.ODSourceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled
open RCompress.LZ.Reservation.Compact.Deflate.Survey

def run : IO Unit := do
  IO.println "input,wire,tokens,projections,strict,matched,short"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  for v in Reference.cases do
    let raw := Reference.raw v
    let xs := license.take v.size
    let .done ts [] := (RCompress.Deflate.Live.tokens .complete 8 raw).1 |
      throw <| IO.userError "tokens"
    let some (bytes,_) := report .powers 127 xs.length ts |
      throw <| IO.userError "run"
    unless bytes == xs do throw <| IO.userError "payload"
    let mut count := 0
    let mut smaller := 0
    let mut low := 0
    for pol in [Strategy.terminal,.minimax,.powers] do
      for k in [1,7,127,128,256,1024] do
        let forecast := price pol k ts
        unless Compact.Deflate.Survey.parse pol k 8 xs.length raw == some (xs,forecast) do
          throw <| IO.userError "projection"
        if forecast.any (fun row => row.compact < row.full) then smaller := smaller+1
        if 0 < xs.length then
          unless (report pol k (xs.length-1) ts).isNone do throw <| IO.userError "credit"
          low := low+1
        count := count+1
    IO.println s!"{v.size},{raw.length},{ts.length},{count},{smaller},{count},{low}"

end Experiments.ODSourceStudy
