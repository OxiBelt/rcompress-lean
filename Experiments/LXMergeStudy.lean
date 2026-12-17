import RCompress.Formats.Shared.Search.LengthPlan

namespace Experiments.LXMergeStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let mut total := 0
  IO.println "base,classes,queries,hits,unfiltered,affixOnly,dimensions"
  for n in [4:32] do
    let bank := band d n
    let source := jobs d.transforms
    let t := buildAt fewer d n
    let mut ok := 0
    let mut cost := 0
    let mut ungated := 0
    let cases := [0,1,bank.size,d.capacity n-1].map fun id =>
      (d.get n id).getD [0]
    let sample := cases ++ [[],[0],List.replicate 32 97,[46,32],[32,97,32]]
    for out in sample do
      let hit := askAt t out
      unless hit == direct d n out do throw <| IO.userError "lookup"
      if hit.isSome then ok := ok+1
      let before := visits bank.size fewer source out
      let after := costAt t out
      unless after ≤ before do throw <| IO.userError "prune"
      cost := cost+after
      ungated := ungated+before
    total := total+ok
    IO.println s!"{n},{t.length},{sample.length},{ok},{sample.length*budget bank.size fewer source},{ungated},{cost}"
  unless total > 0 do throw <| IO.userError "builtin"

end Experiments.LXMergeStudy
