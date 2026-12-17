import RCompress.Algorithms.Reservation.TokenInvoice

namespace Experiments.ODBatchStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled
open RCompress.LZ.Reservation.Compact.Deflate.Survey

def run : IO Unit := do
  IO.println "window,groups,legal,refused,different,exact"
  for w in [256,1024,4096,32768] do
    let mut count := 0
    let mut yes := 0
    let mut less := 0
    for p in [Strategy.terminal,.minimax,.powers] do
      for n in [0,1,w/2,w] do
        let a := Scheduled.seed p w (List.replicate n 65)
        for length in [1,2,7,127,128,255] do
          let ts := List.replicate length (Token.copy 1 258)
          let predicted := project w (p.plan w) n ts
          let result := Compact.Deflate.packet (RCompress.Deflate.Fused.policy w) a (258*length) ts
          if let .ok (out,b,_) := result then
            unless predicted == witness a b out && predicted.compact ==
                Compact.work a.control.bill b.control.bill out.length do
              throw <| IO.userError "prediction"
            if predicted.compact < predicted.full then less := less+1
            yes := yes+1
          else if n != 0 then throw <| IO.userError "unexpected failure"
          count := count+1
    IO.println s!"{w},{count},{yes},{count-yes},{less},{yes}"

end Experiments.ODBatchStudy
