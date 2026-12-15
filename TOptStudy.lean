import RCompress.Formats.Container.TileRestartPlan

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TOptStudy

def split (mask : Nat) (gs : List Word) : Plan := Id.run do
  let mut rev := []
  for (g,i) in gs.zipIdx do
    match rev with
    | [] => rev := [[g]]
    | xs::rs =>
      if mask.testBit (i-1) then rev := [g]::rev else rev := (xs++[g])::rs
  return rev.reverse

def trial (c d n : Nat) : IO Unit := do
  let tail : Wire.Bits := [false,true,false]
  let mut plans := 0
  let mut ties := 0
  let mut cuts := 0
  let mut saved := 0
  for shape in [:2^n] do
    let gs := (List.range n).map fun j => if shape.testBit j then marked c else blank c
    let chosen := Search.plan c d gs
    let stream := wire c d chosen
    let mut low := stream.length+1
    let mut high := 0
    let mut count := 0
    for variant in [:2^(n-1)] do
      let rs := split variant gs
      unless rs.all (·.length ≤ d) do continue
      let size := (wire c d rs).length
      if size < low then
        low := size
        count := 1
      else if size == low then count := count+1
      high := max high size
      plans := plans+1
    unless low == stream.length && chosen.flatten == gs && chosen.all (·.length ≤ d) &&
        parse c d chosen.length (stream++tail) == some (chosen,tail) do
      throw <| IO.userError "oracle"
    if count > 1 then ties := ties+1
    saved := saved+(high-low)
    cuts := cuts+chosen.length
  IO.println s!"{c},{d},{n},{2^n},{plans},{ties},{cuts},{saved}"

end TOptStudy

def main : IO Unit := do
  IO.println "cap,depth,blocks,layouts,proposals,tied_layouts,chosen_runs,range_sum"
  for c in [4,6,8] do
    for d in [1,2,3,4] do
      for n in [:8] do TOptStudy.trial c d n
