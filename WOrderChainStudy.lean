import RCompress.Algorithms.Waves.ChainOrder

open RCompress RCompress.LZ.Wave

namespace WOrderChainStudy

def traces : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun xs =>
    (List.range (n+1)).map fun d => xs++[Op.back (d+1)]

def run (n : Nat) : IO Unit := do
  let rows := (traces n).map fun xs =>
    let edge := (List.range (n+1)).map (parent xs)
    let costs := (List.range 4).flatMap fun r =>
      (List.range (n+1)).map (earliest xs ⟨n,r⟩)
    let good := (edge.zip edge.tail).all (fun x => x.1 ≤ x.2)
    (edge,costs,good)
  let mut pairs := 0
  let mut certified := 0
  let mut lost := 0
  for (a,one,ordered) in rows do
    for (b,two,_) in rows do
      unless (a.zip b).all (fun x => x.2 ≤ x.1) do continue
      pairs := pairs+1
      if ordered then certified := certified+1
      if (one.zip two).any (fun y => y.2 > y.1) then
        if ordered then throw <| IO.userError "comparison"
        lost := lost+1
  IO.println s!"{n},{rows.length},{pairs},{certified},{lost}"

end WOrderChainStudy

def main : IO Unit := do
  IO.println "length,programs,ahead_pairs,ordered_first,any_boundary_loss"
  for n in [:7] do WOrderChainStudy.run n
