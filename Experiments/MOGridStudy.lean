import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.WordTransform

namespace Experiments.MOGridStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,invalid,byteEnabled,total,width,winnersIfEnumerated,orderKey"
  for n in [0,1,2,3,4,5,7,8,12,15,16] do
    for b in [0,19,255,256,1024] do
      let ps := (List.range b).map fun i =>
        let ids := OrderDP.members n ((i*29+i/3+17)%2^n)
        ids ++ ids.reverse
      let s := summarize n ps
      let ref := Pages.apply s
      let r := word.optimize s
      unless r == ref && (b > 255 || Zeta.byte.optimize s == r) do
        throw <| IO.userError "order changed"
      let malformed := { s with pages := 2^n::s.pages }
      unless word.optimize malformed == r && Pages.apply malformed == r do
        throw <| IO.userError "high requirements"
      let w := sumWidth ps r.rev.reverse
      unless w + r.total == b*bits n do throw <| IO.userError "prefix accounting"
      let mut ties := 0
      if n ≤ 5 then
        for order in alternatives n do
          let candidate := sumWidth ps order
          unless w ≤ candidate do throw <| IO.userError "exhaustive search"
          if w == candidate then ties := ties+1
      let code := r.rev.reverse.foldl (fun a x => a*17+x+1) 0
      IO.println s!"{n},{b},{1},{decide (b ≤ 255)},{r.total},{w},{ties},{code}"

end Experiments.MOGridStudy
