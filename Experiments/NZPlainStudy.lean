import RCompress.Algorithms.Reservation.ScheduledPlain

namespace Experiments.NZPlainStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "n,pattern,wire,blocks,checks,ok,creditLow"
  for n in [0,1,2,3,4,7,15,31,127,256,511,1024,4096,65536,131071,131072,131073,262147] do
    for (kind,xs) in [("repeat",List.replicate n (87 : UInt8)),
        ("cycle",(List.range n).map fun i => UInt8.ofNat (i*133+17))] do
      let bytes := Zstd.encodePlain xs
      let mut accepted := 0
      let mut low := 0
      for s in [Strategy.terminal,.minimax,.powers] do
        unless Frames.decode s Zstd.http n bytes == some xs do throw <| IO.userError "plain"
        accepted := accepted+1
        if n > 0 then
          unless (Frames.decode s Zstd.http (n-1) bytes).isNone do throw <| IO.userError "low"
          low := low+1
      IO.println s!"{n},{kind},{bytes.length},{max 1 ((n+131071)/131072)},{accepted+low},{accepted},{low}"

end Experiments.NZPlainStudy
