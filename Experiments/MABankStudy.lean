import RCompress.Formats.Shared.Search.Trade.DictionaryFrontiers

namespace Experiments.MABankStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let js := jobs d.transforms
  let fs := families js
  unless decide (Single js) do throw <| IO.userError "duplicate family"
  IO.println "base,words,groups,maxGroup,targets,onePoint,twoPoints"
  for n in [4:25] do
    let b := Shared.Search.band d n
    let targets := (List.range d.transforms.size).filterMap fun i => d.get n (i*b.size)
    let rates := model b.size n targets
    let mut total := 0
    let mut one := 0
    let mut peak := 0
    for f in fs do
      let g := members js f
      let t := rates f
      peak := max peak g.length
      for allow in [false,true] do
        let answers := (Trade.rows t allow g).solve
        unless answers.map Point.bill == [(extreme t allow g).bill] do
          throw <| IO.userError "conditional dominance"
      let final := (Trade.family t g).solve
      unless 1 ≤ final.length && final.length ≤ 2 do throw <| IO.userError "family cap"
      if final.length == 1 then one := one+1
      total := total+1
    IO.println s!"{n},{b.size},{total},{peak},{targets.length},{one},{total-one}"

end Experiments.MABankStudy
