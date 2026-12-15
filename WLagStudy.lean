import RCompress.Algorithms.Waves.RollingLimits

open RCompress RCompress.LZ.Wave

namespace WLagStudy

def run (w j : Nat) : IO Unit := do
  let mut checked := 0
  let mut looked := 0
  let mut high := 0
  for seed in [:8] do
    let xs := (List.range 64).map fun i =>
      if seed == 0 then Op.back 1 else if (i*13+seed)%7 == 0 then .byte 65
      else .back (1+(i*733+seed*257)%(i+2))
    let some _ := execute [11,12] xs | throw <| IO.userError "input"
    for (x,i) in xs.zipIdx do
      let old := Local.distance xs w j (i+1)
      let get := fun d => Local.distance xs w j (i+1-d)
      let next := Local.advance w j old get
      unless Local.raw w (min (w-1) i) x == Local.distance xs w 0 (i+1) &&
          min (2^j) w ≤ old && old ≤ w && next == Local.distance xs w (j+1) (i+1) do
        throw <| IO.userError "lookup"
      if Local.uses w j old then
        looked := looked+1
        high := max high old
      checked := checked+1
  IO.println s!"{w},{j},{Local.horizon w j},{checked},{looked},{high}"

end WLagStudy

def main : IO Unit := do
  IO.println "width,level,retained,states,lookups,max_lag_seen"
  for w in [0,1,2,3,4,5,7,8,9,16,17,32,64] do
    for j in [:7] do WLagStudy.run w j
