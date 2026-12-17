import RCompress.Algorithms.Reservation.GrowthMember
import RCompress.Experiments.Wrappers

namespace Experiments.NYGzipStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "kind,n,wire,profiles,valid,truncated,wrongTrailer"
  for n in [0,1,2,7,31] do
    let bytes := (List.range n).map fun i => UInt8.ofNat (13*i)
    for (tag,h) in [("plain",({} : Gzip.Header)),("optional",Experiments.Wrappers.metadata)] do
      let wire := Gzip.wrap h bytes (Deflate.serializeFixed (bytes.map Token.lit))
      let tail : Bytes := [0,13,88]
      let mut good := 0
      let mut short := 0
      let mut wrong := 0
      for policy in [Strategy.terminal,.minimax,.powers] do
        unless Members.read policy 3 8 n (wire++tail) == some (bytes,tail) do
          throw <| IO.userError "tail"
        good := good+1
        for k in [0:wire.length] do
          unless (Members.read policy 3 8 n (wire.take k)).isNone do
            throw <| IO.userError "short"
          short := short+1
        for k in [wire.length-8:wire.length] do
          let change := wire.set k (wire[k]! ^^^ 1)
          unless (Members.read policy 3 8 n change).isNone do throw <| IO.userError "corrupt"
          wrong := wrong+1
      IO.println s!"{tag},{n},{wire.length},3,{good},{short},{wrong}"

end Experiments.NYGzipStudy
