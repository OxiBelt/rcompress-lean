import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RegretFormula

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def regret (s : State) (js ks : List Job) : Nat :=
  value s js+value (endAt s js) ks-value s (js++ks)

def main : IO Unit := do
  let samples := [Nested.left,Nested.both,Nested.raw,Nested.right,spike 0]
  let tails := [[]] ++ (samples.map (fun b => [b])) ++
    samples.flatMap (fun a => samples.map fun b => [a,b]) ++
    [Nested.source,(List.replicate 4 Nested.source).flatten]
  IO.println "prefix,state,probes,probeWorst,tails,sampleWorst"
  for n in [:7] do
    let js := jobs (Nested.source.take n)
    for s in [none,some 238,some 239] do
      let ts := none::(List.finRange 241).map some
      let cases := ts.map (fun t => regret s js [gate t])
      let worst := cases.foldl max 0
      let observed := (tails.map (fun xs => regret s js (jobs xs))).foldl max 0
      unless observed ≤ worst && worst ≤ 14 do throw <| IO.userError "future"
      IO.println s!"{n},{(s.map Fin.val).getD 241},{ts.length},{worst},{tails.length},{observed}"
