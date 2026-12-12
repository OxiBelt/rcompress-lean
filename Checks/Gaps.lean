import Checks.Common

namespace Checks
open RCompress Zstd Zstd.Quotient

def gaps : IO Unit := do
  let mut probed := 0
  for a in classes do
    for b in classes do
      let query := challenge a b
      let one := projected a query
      let two := projected b query
      verify "attained gap" (one == two + gap a b && query.length == 2)
      verify "full transitions" (original (lift a) query == some one &&
        original (lift b) query == some two)
      for q in probes do
        let path := (List.replicate 17 (query ++ q)).flatten
        verify "long path" (projected a path ≤ projected b path + gap a b)
        probed := probed+1
  let mut rows := 0
  for i in [:4096] do
    let options := classes.zipIdx.map fun (c,k) =>
      Label.mk c (if i.testBit k then 10 else 11)
    let kept := Frontier.prune id options
    verify "three labels" (kept.length ≤ 3 && options.all (fun u =>
      kept.any fun v => decide (v.le u)))
    rows := rows+1
  for k in Experiments.ThreeWinners.casesToCheck do
    for l in Experiments.ThreeWinners.variants do
      let wire := Experiments.ThreeWinners.wire k l
      verify "wire witness" (Zstd.decode http k.source.length wire == some k.source &&
        wire.length == k.minimum + (if l == k.winner then 0 else 1))
  IO.println s!"checked {probed} FSE continuations, {rows} two-price frontiers and all three winners"

end Checks
