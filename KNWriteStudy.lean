import RCompress.Formats.Deflate.Coupled.NibblePack

open RCompress Wire Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "first,second,wire,ordinary_little_order,match,first_end,second_end"
  let mut seen := List.replicate 256 0
  for x in [:16] do
    for y in [:16] do
      let u := fuse x y
      let naive := x+16*y
      unless pack (high 4 x++high 4 y) == [u] && first u == x && second u == y do
        throw <| IO.userError "pair"
      seen := seen.modify u.toNat (·+1)
      IO.println s!"{x},{y},{u.toNat},{naive},{u.toNat == naive},{x == 15},{y == 15}"
  unless seen.all (· == 1) do throw <| IO.userError "permutation"
