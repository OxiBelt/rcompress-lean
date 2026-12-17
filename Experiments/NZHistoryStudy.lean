import RCompress.Algorithms.Reservation.ScheduledPresets

namespace Experiments.NZHistoryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "id,distance,output,checksum,dictBytes,wireBytes,successful,short,missing"
  let data := (List.range 67).map fun i => UInt8.ofNat (i*11+3)
  for id in [1,255,256,32768,65536] do
    for d in [1,3,7,31,67] do
      for n in [3,7,31,127,513] do
        for hash in [false,true] do
          let some (dict,wire) := Zstd.Dict.Echo.build id d n data hash |
            throw <| IO.userError "recipe"
          let out := Zstd.Dict.Echo.target data d n
          let mut valid := 0
          let mut low := 0
          let mut required := 0
          for s in [Strategy.terminal,.minimax,.powers] do
            unless (Frames.decode s Zstd.http n wire).isNone do throw <| IO.userError "required"
            required := required+1
            for r in [WindowRule.rfc,.inclusive] do
              unless Frames.usingDictionary s r n dict wire == some out do
                throw <| IO.userError "dictionary"
              unless (Frames.usingDictionary s r (n-1) dict wire).isNone do
                throw <| IO.userError "limit"
              valid := valid+1
              low := low+1
          IO.println s!"{id},{d},{n},{hash},{dict.length},{wire.length},{valid},{low},{required}"

end Experiments.NZHistoryStudy
