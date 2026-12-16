import RCompress.Formats.Deflate.Coupled.ZeroPrefix

open RCompress Deflate

def possible (n cost : Nat) :=
  (List.range 3).any (fun l => 2*n ≤ 5*cost+236*l && 8*l ≤ cost)

def main : IO Unit := do
  IO.println "budget,possible_indices,smallest_interior,largest_interior"
  for cap in [12:19] do
    let prices := List.range (cap+1)
    let splits := (List.range 256).filter fun i =>
      prices.any (fun x => possible i x && possible (255-i) (cap-x))
    let away := splits.filter (fun i => 0 < i && i < 255)
    if cap < 16 then
      unless splits.isEmpty do throw <| IO.userError "price"
    if cap == 16 then
      unless splits == [0]++List.range' 117 22++[255] do throw <| IO.userError "support"
    IO.println s!"{cap},{splits.length},{away.headD 0},{away.getLast?.getD 0}"
