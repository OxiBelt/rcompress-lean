import RCompress.Algorithms.Waves.ModeScan

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WScanStudy

def test (r n pattern mode : Nat) : IO Unit := do
  let ms := Profile.menu r
  let f : Fee := fun m => match mode with
    | 0 => 1+m.stages
    | 1 => 3+m.stages/2
    | _ => 1+(r-m.stages)
  let xs := (List.range n).map fun i =>
    match pattern with
    | 0 => Op.byte 0
    | 1 => .back 1
    | 2 => .back 7
    | _ => if i%5 == 0 then .byte 1 else .back (i%9+1)
  let actual := Skip.estimate ms f xs
  unless actual == Roll.Register.estimate ms f xs && actual == (plan ms f xs).map DP.Path.cost do
    throw <| IO.userError "objective"
  let ordered := Skip.sorted f ms
  let mut q := start (2^r) (r-1) ms
  let mut kept := 0
  let mut old := 0
  let mut largest := 0
  for x in xs do
    q := step q x
    let chosen := Skip.select ordered q.sizes
    old := old+Skip.queries q.sizes
    kept := kept+Skip.queries chosen
    largest := max largest chosen.length
  unless kept ≤ old && (ordered || kept == old) do throw <| IO.userError "scan"
  let charged := (ms.length-1) + (if ordered then n*ms.length else 0)
  let avoided := old-kept
  let minimum := if avoided == 0 then 0 else charged/avoided+1
  IO.println s!"{2^r},{n},{pattern},{mode},{ordered},{old},{kept},{largest},{charged},{minimum},{actual.getD 0}"

end WScanStudy

def main : IO Unit := do
  IO.println "width,length,pattern,fee,ordered,before,after,max_row,comparison_bound,first_winning_price_or_zero,cost"
  for r in [0,1,2,3,4,5,6] do
    for length in [0,1,17,256,2048] do
      for kind in [:4] do
        for fee in [:3] do WScanStudy.test r length kind fee
