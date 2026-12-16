import RCompress.Formats.Zstd.Huffman.Pairs.PairPacking

open RCompress Wire Zstd Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "first_wire,second_wire,packed,marker,empty_marker,forward_miss"
  for x in [:16] do
    for y in [:16] do
      let u := pair x y
      let bits := high 4 y ++ high 4 x
      unless Reverse.finish bits == [u,1] && Reverse.finish (high 4 x) == [pair x 1] &&
          lo u == x && hi u == y do throw <| IO.userError "packing"
      IO.println s!"{x},{y},{u.toNat},{(pair x 1).toNat},1,{pack bits != [u]}"
