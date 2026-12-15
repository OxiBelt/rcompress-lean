import RCompress.Formats.Container.TradeScan

open RCompress RCompress.Container Placement Trade Trade.Sweep

namespace TScanStudy

def row (eligible : Bool) (seed i : Nat) : Site :=
  let k := i/(1+seed%3)
  let size := (k*(3+seed)+7)%17
  let endPos := if eligible then 0 else size+k/2
  ⟨i,0,0,0,0,⟨size,k/(2+seed%4),endPos⟩⟩

def test (n m : Nat) : IO Unit := do
  let mut kept := 0
  let mut localCount := 0
  let mut ties := 0
  for seed in [0:24] do
    let own := (List.range n).map (row false seed)
    let other := (List.range m).map (row true (seed+1))
    let winners := compareWith Site.cost own other
    let alone := compareWith Site.cost own []
    unless winners == oracle Site.cost (other++own) own && alone == oracle Site.cost own own do
      throw <| IO.userError "sweep"
    kept := kept+winners.length
    localCount := localCount+alone.length
    ties := ties+alone.length-(alone.map Site.cost).eraseDups.length
  IO.println s!"{n},{m},24,{n*24},{localCount},{ties},{kept}"

end TScanStudy

def main : IO Unit := do
  IO.println "targets,external,seeds,queries,local_kept,local_extra_ties,combined_kept"
  for n in [0,1,2,4,7,16,64,128,256] do
    for m in [0,1,4,8,32,64] do TScanStudy.test n m
