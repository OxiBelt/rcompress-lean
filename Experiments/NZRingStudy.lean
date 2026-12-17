import RCompress.Algorithms.Reservation.ReachScheduled

namespace Experiments.NZRingStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "rule,window,dict,scenarios,smaller,strictWindow,totalActive,savedCeiling"
  for rule in [Zstd.WindowRule.rfc,.inclusive] do
    for w in [0,1,2,4,127,256,1024,32768,131072,2^23] do
      for dict in [0,1,17] do
        let src : Sources := ⟨w,Array.replicate dict 65,rule⟩
        let mut n := 0
        let mut less := 0
        let mut saved := 0
        let mut used := 0
        let mut limit := 0
        for credit in [0,1,7,31,511,1024,4096] do
          let cap := Frames.ceiling src credit
          for prior in [0,min 1 credit,credit/2,credit] do
            let a := Scheduled.seed .terminal cap (List.replicate prior 7)
            let t := Buffer.stage a
            unless min (src.ctx.reach prior) prior ≤ t.available && cap ≤ src.window &&
                cap ≤ credit do throw <| IO.userError "source"
            if cap < src.ceiling then less := less+1
            if src.ceiling < src.window then limit := limit+1
            saved := saved+src.ceiling-cap
            used := used+a.ring.used
            n := n+1
        IO.println s!"{repr rule},{w},{dict},{n},{less},{limit},{used},{saved}"

end Experiments.NZRingStudy
