import RCompress.Algorithms.Reservation.TokenMeasurements

namespace Experiments.ODMeasureStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled
open RCompress.LZ.Reservation.Compact.Deflate.Survey

def run : IO Unit := do
  IO.println "window,cases,success,invalid,rows,strict"
  for w in [256,1024,32768] do
    let limits := RCompress.Deflate.Fused.policy w
    let mut casesCount := 0
    let mut ok := 0
    let mut entries := 0
    let mut less := 0
    for p in [Strategy.terminal,.minimax,.powers] do
      let a := Buffer.create (p.plan w)
      for k in [0,1,7,127,128,256] do
        let tokens := Token.lit 71 :: List.replicate 259 (.copy 1 258)
        for part in [tokens,Token.copy 1 7 :: tokens,tokens++[.copy 0 3],[]] do
          let parts := Scheduled.group k part
          let run := observed limits a 100000 parts
          let ref := Compact.Deflate.batches limits a 100000 parts
          let bill := forecast w (p.plan w) 0 parts
          unless run == ref.map (·,bill) && bill.length == parts.length-1 do
            throw <| IO.userError "record"
          if run.isSome then
            ok := ok+1
            entries := entries+bill.length
            less := less+(bill.filter (fun r => r.compact < r.full)).length
          casesCount := casesCount+1
    IO.println s!"{w},{casesCount},{ok},{casesCount-ok},{entries},{less}"

end Experiments.ODMeasureStudy
