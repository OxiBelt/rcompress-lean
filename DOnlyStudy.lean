import RCompress.Experiments.MixedAlias
import RCompress.Experiments.AliasEdges

open RCompress Wire LZ Deflate Deflate.Variant

namespace DOnlyStudy

def paths (b : Dynamic.Books) : Nat → List (Nat × Bits)
  | 0 => [(0,emit b.ll b.dd none)]
  | m+1 => (paths b m).flatMap fun (k,xs) =>
      [(k,Variant.standard b 1 ++ xs),(k+1,alternate b 1 ++ xs)]

def trial (name : String) (b : Dynamic.Books) (m : Nat) (pre : List Token) : IO Unit := do
  let ts := pre ++ List.replicate m (Token.copy 1 258)
  let init := pre.flatMap (fun t => emit b.ll b.dd (some t))
  let candidate := shortest b ts
  let optimal := Learn.fast ts
  let strict := body b.ll b.dd ts
  let all := paths b m
  let suffix := low 8 127
  let mut seen := 0
  let mut ties := 0
  let mut globalTies := 0
  let mut overhead := 0
  for (k,data) in all do
    let bs := init++data
    let strictRead := readBody b.ll b.dd (ts.length+1) (bs++suffix)
    unless tokens b.ll b.dd (ts.length+1) (bs++suffix) == some (ts,suffix) &&
        (strictRead == some (ts,suffix)) == (k == 0) &&
        bs.length + k * ordinary b == strict.length + k * (extension b+5) &&
        optimal.length ≤ candidate.length && candidate.length ≤ bs.length &&
        (k == 0 || optimal.length < bs.length) do
      throw <| IO.userError "tag"
    if k > 0 && k < m then
      unless (candidate.length == bs.length) == (ordinary b == extension b+5) do
        throw <| IO.userError "local tie"
      seen := seen+1
      if candidate.length == bs.length then ties := ties+1
      if optimal.length == bs.length then globalTies := globalTies+1
      if seen == 1 then overhead := bs.length-optimal.length
      else overhead := min overhead (bs.length-optimal.length)
  IO.println s!"{name},{m},{pre.length},{all.length},{seen},{ties},{globalTies},{optimal.length},{candidate.length},{overhead}"

end DOnlyStudy

def main : IO Unit := do
  IO.println "tree,m,prefix,schedules,mixed,local_ties,global_ties,optimal,fixed,min_mixed_gap"
  let skew := [(0,16),(1,8),(2,4),(3,2)].flatMap fun (a,n) => List.replicate n (Token.lit a)
  let tail := List.replicate 32 (Token.copy 1 257)
  for m in [2:9] do
    DOnlyStudy.trial "ordinary" Variant.Examples.short285 m []
    DOnlyStudy.trial "alternate" Variant.Examples.short284 m []
    DOnlyStudy.trial "equal" Variant.Examples.equalPrices m []
    DOnlyStudy.trial "priced" Variant.Examples.equalPrices m (skew++tail)
