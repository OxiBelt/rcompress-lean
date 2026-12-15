import RCompress.Algorithms.Waves.QuotientRanks

open RCompress LZ LZ.Wave Rebase.Uniform

namespace WRankStudy

def test (s : Nat) : IO Unit := do
  let mut longest := 0
  let mut queries := 0
  let mut total := 0
  let mut dense := 0
  for n in [s*s:(s+1)*(s+1)] do
    for floor in [1,2,3,5,8,13,21,n,n+1] do
      let g : Curve := ⟨n,floor⟩
      let mut last := 0
      let mut observed := 0
      for k in [:n+2] do
        if k > 0 then
          let price := g.fee k
          if k == 1 || price < last then observed := observed+1
          last := price
        unless g.rank k == observed && observed ≤ min k (2*s+1) do
          throw <| IO.userError "rank"
        queries := queries+1
      unless (g.dense (n+1)).length == observed do throw <| IO.userError "filter"
      longest := max longest observed
      total := total+observed
      dense := dense+n+1
  unless longest == 2*s+1 do throw <| IO.userError "sharp"
  IO.println s!"{s},{s*(s+2)},{queries},{dense},{total},{longest}"

end WRankStudy

def main : IO Unit := do
  IO.println "root,sharp_mass,rank_queries,positive_keys,records,maximum"
  for s in [1:25] do WRankStudy.test s
