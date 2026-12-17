import RCompress.Formats.Container.Rolling.OverflowCharge

namespace Experiments.OEWorkStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,quantum,blocks,steps,reads,rotated,output,peakQueue"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  let w : Brotli.Window := ⟨10,false⟩
  for n in [1,127,1008,1009,2048,4096] do
    for quantum in [0,n/4,n/2,n-1,n] do
      let total := 5*n
      let mut f := start .minimax total std.context src false
      let mut reads := 0
      let mut turns := 0
      let mut peak := 0
      let mut accepted := 0
      for i in [0:6] do
        let prefixBits := if i == 0 then w.wire else []
        let input := if i == 5 then [3] else
          Wire.pack (prefixBits ++ Brotli.rawBlock prefixBits.length (List.replicate n (UInt8.ofNat i)))
        let k := if i == 5 then total-f.claimed else quantum
        reads := reads+(additions f input k).length
        turns := turns+rotations f input k
        let some (next,out) := advance f input k | throw <| IO.userError "step"
        f := next
        peak := max peak f.held
        accepted := accepted+out.length
        unless turns ≤ reads && reads ≤ max f.claimed f.flow.state.stored.size &&
            accepted == f.claimed do throw <| IO.userError "volume"
      unless f.closed && f.held == 0 && reads == total do throw <| IO.userError "end"
      IO.println s!"{n},{quantum},5,6,{reads},{turns},{accepted},{peak}"

end Experiments.OEWorkStudy
