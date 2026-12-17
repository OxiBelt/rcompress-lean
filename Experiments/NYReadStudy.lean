import RCompress.Formats.Deflate.Encode
import RCompress.Algorithms.Reservation.GrowthRead

namespace Experiments.NYReadStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "w,seed,requests,accepted,refused,suffixBytes,creditFailures"
  let ts := [Token.copy 2 7,.lit 3,.copy 3 19,.copy 1 258]
  let wire := Deflate.serializeFixed ts
  let suffix : Bytes := [255,0,19]
  for w in [0,1,2,3,4,7,256,32768,65536] do
    for h in [([] : Bytes),[65],[65,66],[65,66,67,68]] do
      let mut total := 0
      let mut pass := 0
      let mut leftover := 0
      let mut denied := 0
      for s in [Strategy.terminal,.minimax,.powers] do
        for n in [0,1,2,3,4,7] do
          for k in [0,7,27,284,285,286] do
            let out := Raw.parse s n .complete 8 w h k (wire++suffix)
            let expected := Deflate.readStream .complete w h k (wire++suffix)
            unless out == expected do throw <| IO.userError "reference"
            if let some (xs,tail) := out then
              unless tail == suffix && xs.length == 285 do throw <| IO.userError "tail"
              pass := pass+1
              leftover := leftover+tail.length
            else if k < 285 && w ≥ 3 && h.length ≥ 2 then denied := denied+1
            total := total+1
      IO.println s!"{w},{h.length},{total},{pass},{total-pass},{leftover},{denied}"

end Experiments.NYReadStudy
