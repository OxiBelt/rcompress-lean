import RCompress.Algorithms.Reservation.TokenGrouping

namespace Experiments.NYSplitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "tokens,requested,batches,minTokens,maxTokens,empty,largestOutput"
  for n in [0,1,2,7,8,15,31,127,256,511,4096] do
    let ts := (List.range n).map fun i => if i%5 == 0 then Token.lit 37 else .copy 1 (3+i%256)
    for width in [0,1,2,3,7,8,31,64,127,256,1024,n,n+1] do
      let parts := Scheduled.group width ts
      let sizes := parts.map List.length
      let outputs := parts.map (fun block => (block.map Token.size).sum)
      let empty := (sizes.filter (· == 0)).length
      let maxOutput := outputs.max?.getD 0
      unless parts.flatten == ts && parts.length ≤ n && empty == 0 &&
          (sizes.max?.getD 0) ≤ max 1 width && maxOutput ≤ max 1 width*258 do
        throw <| IO.userError "batch"
      IO.println s!"{n},{width},{parts.length},{sizes.min?.getD 0},{sizes.max?.getD 0},{empty},{maxOutput}"

end Experiments.NYSplitStudy
