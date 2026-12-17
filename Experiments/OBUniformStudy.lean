import RCompress.Algorithms.Reservation.InvariantEvents
import RCompress.Spec.EchoCut

namespace Experiments.OBUniformStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "n,limit,pairs,ticks,distinctCap,distinctPlan,closed,valid"
  let some std := standard | throw <| IO.userError "standard"
  for n in [2,7,15,31,127,257,511,1008] do
    let xs := (List.range n).map fun i => UInt8.ofNat (11*i+1)
    let opening := Echo.begin ⟨10,false⟩ xs
    let tail := Echo.again n
    for k in [n-1,n,n+n-1,n+n,n+n+913] do
      let mut pairs := 0
      let mut ticks := 0
      let mut different := 0
      let mut queue := 0
      let mut closed := 0
      let mut valid := 0
      for (a,b) in [(Strategy.terminal,Strategy.minimax),(.minimax,.powers),(.powers,.terminal)] do
        for extra in [[],[0]] do
          let mut f := Growth.begin ⟨a,k⟩ std.context (ordinary std) false
          let mut g := Growth.begin ⟨b,k⟩ std.context (ordinary std) false
          for packet in [opening.take 1,opening.drop 1,[],tail.take 1,tail.drop 1,extra] do
            let u := f.feed packet
            let v := g.feed packet
            unless observed u == observed v && u.out == v.out && u.suffix == v.suffix do
              throw <| IO.userError "divergence"
            f := u.drain
            g := v.drain
            if f.state.stored.tape.base.cells.size != g.state.stored.tape.base.cells.size then
              different := different+1
            if f.control.pending != g.control.pending then queue := queue+1
            ticks := ticks+1
          if (observed f).phase == .closed then closed := closed+1
          if f.finish then valid := valid+1
          pairs := pairs+1
      IO.println s!"{n},{k},{pairs},{ticks},{different},{queue},{closed},{valid}"

end Experiments.OBUniformStudy
