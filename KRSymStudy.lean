import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.PriceSymmetry

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "jobs,predecessors,targets,comparisons,unchargedMisses,correctedMisses"
  let variants : List State := [none,some 0,some 8,some 48,some 120,some 238,some 239,some 240]
  for n in [0,1,2,3,6,8,12,24,48] do
    let js := jobs ((List.replicate 8 Nested.source).flatten.take n)
    let mut changed := 0
    for s in variants do
      for t in variants do
        let a := terminal s js t
        let b := terminal t js.reverse s
        unless a+credit s == b+credit t do throw <| IO.userError "symmetry"
        if a != b then changed := changed+1
    unless value none js == value none js.reverse do throw <| IO.userError "reverse"
    IO.println s!"{n},{variants.length},{variants.length},{variants.length^2},{changed},0"
