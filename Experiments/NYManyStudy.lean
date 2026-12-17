import RCompress.Algorithms.Reservation.GrowthGzip
import RCompress.Experiments.Wrappers

namespace Experiments.NYManyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "members,bytes,archive,queries,accepted,insufficient,trailingRejected"
  for m in [1,2,3,7,16] do
    let ns := (List.range m).map (fun i => (i*7)%29)
    let parts := ns.map fun n => (List.range n).map fun j => UInt8.ofNat (7*j+n)
    let wire := parts.flatMap fun bytes => Gzip.wrap Experiments.Wrappers.metadata bytes
      (Deflate.serializeFixed (bytes.map Token.lit))
    let raw := parts.flatten
    let mut ok := 0
    let mut short := 0
    let mut tails := 0
    for s in [Strategy.terminal,.minimax,.powers] do
      for n in [0,1,3,17,64] do
        for bound in [0,raw.length-1,raw.length,raw.length+1] do
          let result := Members.decode s n 16 bound wire
          unless result == (if raw.length ≤ bound then some raw else none) do
            throw <| IO.userError "archive"
          if result.isSome then ok := ok+1 else short := short+1
        unless (Members.decode s n 16 raw.length (wire++[0])).isNone do
          throw <| IO.userError "extra"
        tails := tails+1
    IO.println s!"{m},{raw.length},{wire.length},{ok+short},{ok},{short},{tails}"

end Experiments.NYManyStudy
