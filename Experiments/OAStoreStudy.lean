import RCompress.Algorithms.Reservation.GrowingWindows
import RCompress.Experiments.Shared

namespace Experiments.OAStoreStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "large,bits,window,inputs,exact,short,ordinaryRefusal,maxPlan"
  let some std := standard | throw <| IO.userError "standard"
  let dict := Experiments.SharedVectors.custom.put
  for ext in [false,true] do
    for bits in [10:(if ext then 63 else 25)] do
      let w : Window := ⟨bits,ext⟩
      let mut ok := 0
      let mut low := 0
      let mut plain := 0
      let mut width := 0
      for n in [0,1,7,33] do
        let xs := (List.range n).map fun i => UInt8.ofNat (37*i+5)
        let wire := Shared.windowStore w xs
        let parts := [wire.take 1,[],(wire.drop 1).take 1,wire.drop 2]
        for pol in [Strategy.terminal,.minimax,.powers] do
          let q : Settings := ⟨pol,n⟩
          let plan := q.plan (max 2 w.size)
          unless plan == pol.plan n && plan.length ≤ n.log2+2 do throw <| IO.userError "width"
          width := max width plan.length
          for flag in [false,true] do
            unless Growth.shared q std flag dict parts == some xs do throw <| IO.userError "shared"
            ok := ok+1
            if n > 0 then
              unless (Growth.shared ⟨pol,n-1⟩ std flag dict parts).isNone do
                throw <| IO.userError "short"
              low := low+1
          let ordinaryResult := Growth.decode q std.context (ordinary std) false parts
          unless ordinaryResult == (if ext then none else some xs) do throw <| IO.userError "mode"
          if ordinaryResult.isNone then plain := plain+1
      IO.println s!"{ext},{bits},{w.size},4,{ok},{low},{plain},{width}"

end Experiments.OAStoreStudy
