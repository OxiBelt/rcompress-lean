import RCompress.Algorithms.Reservation.SeedScheduled
import RCompress.Algorithms.Reservation.CompactBlock

namespace Experiments.OCZstdStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "window,checks,eligible,one,zero,largest,bytes"
  for w in [0,1,7,1024,32768,131072,131073,262144,2^23] do
    let mut tests := 0
    let mut expected := 0
    let mut positives := 0
    let mut largest := 0
    let mut bytes := 0
    for rule in [WindowRule.rfc,.inclusive] do
      for dict in [#[],#[37]] do
        let src : Sources := ⟨w,dict,rule⟩
        let n := blockLimit w
        for pol in [Scheduled.Strategy.terminal,.minimax,.powers] do
          let limit := 3*n+1
          let a := Scheduled.seed pol (Scheduled.Frames.ceiling src limit) (List.replicate n 44)
          for k in [n-1,n] do
            let block := RCompress.Zstd.selectBlock false (List.replicate k 72)
            let some (out,_) := buffered src noTracks a.ring n (limit-n) block |
              throw <| IO.userError "block"
            let b := Compact.push a out
            let saved := Compact.saved a.control.bill b.control.bill out.size
            let allowed := rule == .rfc && dict.isEmpty && 0 < w && w ≤ 131072 && k == w
            unless saved == (if allowed then 1 else 0) && b.ring == (Buffer.Batch.push a out).ring do
              throw <| IO.userError "saving"
            if allowed then expected := expected+1
            if saved > 0 then positives := positives+1
            largest := max largest saved
            bytes := bytes+out.size
            tests := tests+1
    IO.println s!"{w},{tests},{expected},{positives},{tests-positives},{largest},{bytes}"

end Experiments.OCZstdStudy
