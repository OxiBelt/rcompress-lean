import RCompress.Algorithms.Reservation.GrowingSource

namespace Experiments.OACopyStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "window,prior,ordinary,shared,spill,overlap,extraBeyondWindow"
  let dict := (List.range 37).map (fun i => UInt8.ofNat (64+i)) |>.toArray
  for w in [0,1,2,3,7,31,1024] do
    for n in [0,1,3,8,31,67] do
      let old := (List.range n).map fun i => UInt8.ofNat (185+i)
      let mut ordinary := 0
      let mut shared := 0
      let mut spill := 0
      let mut overlap := 0
      let mut excess := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        let base := Buffer.Batch.push (Buffer.create (pol.plan (max 2 w))) old.toArray
        for tail in [#[],#[111],#[99,100,101,102,103,104]] do
          let h := old.toArray ++ tail
          let t : LZ.Tape := ⟨base.ring,tail⟩
          let m := min w h.size
          for k in [0,1,3,7,17,48] do
            for d in [1,3,m] do
              if 0 < d && d ≤ m then
                unless old ++ (t.copy d k).out.toList == (LZ.appendCopy h d k).toList do
                  throw <| IO.userError "copy"
                ordinary := ordinary+1
            for j in [1,3,7,37] do
              let d := m+j
              let out := cross t dict d j k
              let full := fromDictionary dict h d j k
              unless old ++ out.out.toList == full.toList do throw <| IO.userError "shared"
              shared := shared+1
              if j < k then spill := spill+1
              if d < k then overlap := overlap+1
              if m < t.available then excess := excess+1
      IO.println s!"{w},{n},{ordinary},{shared},{spill},{overlap},{excess}"

end Experiments.OACopyStudy
