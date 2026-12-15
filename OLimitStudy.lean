import RCompress.Formats.Container.PlacementLimits

open RCompress RCompress.Container Placement Trade

namespace OLimitStudy

def sample (d n : Nat) (move : Bool) : Template :=
  let start := 2^63-d
  let es := (List.range n).map fun i => Placement.Trials.row (start+i*4)
  ⟨[Placement.Trials.row 5],es,if move then start else 0,move⟩

def trial (n : Nat) (move : Bool) : IO Unit := do
  let mut accepted := 0
  let mut badBase := 0
  let mut afterShift := 0
  for d in [0:200] do
    let t := sample d n move
    let x := solve t
    let d₀ := shifted t 0
    let predicted := Placement.valid d₀ && limits (latest t.later) x
    unless predicted == (choose t).isSome do throw <| IO.userError "address"
    if predicted then accepted := accepted+1
    else if Placement.valid d₀ then afterShift := afterShift+1
    else badBase := badBase+1
  IO.println s!"{n},{move},200,{accepted},{badBase},{afterShift}"

end OLimitStudy

def main : IO Unit := do
  IO.println "moving,repeat,cases,accepted,base_refusals,new_refusals"
  for n in [1,2,3,4,8,12,16] do
    for move in [false,true] do OLimitStudy.trial n move
  for k in [0:20] do
    for b in [2^63-k,2^63+k] do
      unless decide (Activation.frame b ≤ 2^63+8) == decide (b < 2^63) do
        throw <| IO.userError "length cap"
  for (_,ps) in Batch.Gaps.groups do
    for i in [0:ps.length+1] do
      let s := Batch.gap ps i
      unless (s.pick.isSome == passes s (solve s.template)) do throw <| IO.userError "split"
