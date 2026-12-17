import RCompress.Algorithms.Reservation.CompactTokens

namespace Experiments.OCPacketStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "window,tokens,maximumOutput,strategies,gain,sharp,maxHistory"
  for w in [256,512,1024,2048,4096,8192,16384,32768] do
    let start := w/258
    for k in [1,max 1 start,start+1,127,128,256] do
      let request := List.replicate k (Token.copy 1 258)
      let mut hits := 0
      let mut largest := 0
      let expected := k*258-w
      for p in [Strategy.terminal,.minimax,.powers] do
        let a := Scheduled.seed p w (List.replicate w 44)
        let .ok (out,b,0) := Compact.Deflate.packet (RCompress.Deflate.Fused.policy w) a (k*258) request |
          throw <| IO.userError "batch"
        let extra := Compact.saved a.control.bill b.control.bill out.length
        unless extra == expected && out == List.replicate (k*258) 44 &&
            b.ring.retained == List.replicate w 44 do throw <| IO.userError "gain"
        hits := hits+1
        largest := max largest b.ring.cells.size
      IO.println s!"{w},{k},{k*258},3,{expected},{hits},{largest}"

end Experiments.OCPacketStudy
