import RCompress.Algorithms.Reservation.ScheduledEntropy

namespace Experiments.NZFSEStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "n,blockLimit,enabled,frames,raw,rle,compressed,wire,positive,shortCredit"
  let src := Zstd.Group.greedy 257 16
  for n in [0,1,7,15,31,47,128,257,511,1024] do
    let data := (List.range n).map fun i => UInt8.ofNat ((i/7+i/19)%6+65)
    for size in [16,47,128,4096] do
      for enabled in [false,true] do
        let engine := Zstd.Group.engine src enabled
        let parts := Zstd.Group.blocks engine size data
        let wire := Zstd.Group.frame engine size data
        let kinds := fun k => (parts.filter fun b => b.kind == k).length
        let mut checks := 0
        let mut bad := 0
        for s in [Strategy.terminal,.minimax,.powers] do
          for rule in [WindowRule.rfc,.inclusive] do
            let reader := Frames.decode s (Zstd.Group.profile rule)
            unless reader n wire == some data do throw <| IO.userError "group"
            checks := checks+1
            if n > 0 then
              unless (reader (n-1) wire).isNone do throw <| IO.userError "insufficient"
              bad := bad+1
        IO.println s!"{n},{size},{enabled},1,{kinds 0},{kinds 1},{kinds 2},{wire.length},{checks},{bad}"

end Experiments.NZFSEStudy
