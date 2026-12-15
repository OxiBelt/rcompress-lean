import RCompress.Formats.Container.TradeDuality

open RCompress RCompress.Container Placement Trade Trade.Sweep

namespace TDualStudy

def side (left : Bool) (seed n : Nat) : List Site :=
  (List.range n).map fun i =>
    let d := i/(1+seed%5)
    let k := (d*37+seed*29)%23
    let q := d/3
    let other := if seed == 0 then k else k+d/2
    let cost := if left then Trade.Cost.mk other q k else Trade.Cost.mk k q other
    ⟨2*i+left.toNat,0,0,0,0,cost⟩

def run (n m : Nat) : IO Unit := do
  let mut total := 0
  let mut kept := 0
  let mut ties := 0
  let mut displaced := 0
  for seed in [0:17] do
    let a := side true seed n
    let b := side false seed m
    let whole := b.reverse ++ a
    let actual := combine a b
    let localOnly := frontier b.reverse ++ frontier a
    unless actual == frontier whole &&
        (actual.map Site.query).eraseDups.length == actual.length do
      throw <| IO.userError "alignment"
    kept := kept+actual.length
    total := total+whole.length
    ties := ties+actual.length-(actual.map Site.cost).eraseDups.length
    displaced := displaced+(localOnly.length-actual.length)
  IO.println s!"{n},{m},{total},{kept},{ties},{displaced}"

end TDualStudy

def main : IO Unit := do
  IO.println "early,late,targets,kept,extra_ties,locally_kept_but_dominated"
  for n in [0,1,2,3,4,7,16,64,128] do
    for m in [0,1,2,5,12,64,128] do TDualStudy.run n m
