import RCompress.Formats.Zstd.Templates.Schedule.Robust.RiskOracle

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def words (alphabet : List Job) : Nat → List (List Job)
  | 0 => [[]]
  | n+1 => (words alphabet n).flatMap fun xs => alphabet.map (·::xs)

def main : IO Unit := do
  IO.println "length,inputs,states,outcomes,orderedPairs,reducedRisk,moreCost,peak"
  let types : List Job := [⟨5,9,[]⟩,⟨29,21,[240]⟩,⟨41,27,[240]⟩,⟨41,27,[0,240]⟩]
  for n in [:6] do
    let inputs := words types n
    let mut size := 0
    let mut pairs := 0
    let mut lower := 0
    let mut premium := 0
    let mut worst := 0
    for js in inputs do
      for s in [none,some 0,some 240] do
        let a := decideBatch s js
        let choices := outcomes s js
        let old := (endAt s js,value s js)
        let before := regret choices old
        let now := (exitState s a.marks,a.cost)
        unless exhaustive s js == some a.risk && choices.contains now &&
            regret choices now == a.risk && a.risk ≤ before do
          throw <| IO.userError "minimax"
        size := size+choices.length
        pairs := pairs+choices.length^2
        if a.risk < before then lower := lower+1
        if old.2 < now.2 then premium := premium+1
        worst := max worst a.risk
    IO.println s!"{n},{inputs.length},3,{size},{pairs},{lower},{premium},{worst}"
