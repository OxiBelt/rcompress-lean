import RCompress.Formats.Container.TileBlockDP

open RCompress RCompress.Container Tiles Tiles.Blocks Tiles.Blocks.Restart

def main : IO Unit := do
  IO.println "cap,final_bits,after_blank,after_resource,difference,witnesses,observations,shapes"
  for c in [4:104] do
    let a := shortWidth c
    let b := longWidth c
    let w := fixedWidth c
    unless a < b && b ≤ w && w ≤ a+2 do throw <| IO.userError "envelope"
    let mut witnesses := 0
    let mut observations := 0
    let mut shapes := 0
    for m in [1,2,4,8] do
      let mut values := []
      for r in [:m] do
        let input := exampleOf c m r
        unless pack c input.flatten == input && input.length == m && hits input == r do
          throw <| IO.userError "shape"
        let bits := (emit (previous c) c input).length
        unless bits == price c m r do throw <| IO.userError "price"
        values := bits::values
        witnesses := witnesses+1
      unless values.eraseDups.length == m do throw <| IO.userError "image"
      observations := observations+values.eraseDups.length
    for pattern in [0:64] do
      let sample := (List.range 6).map fun j =>
        if pattern.testBit j then marked c else blank c
      let answer := w+5*a+(sample.tail.countP lead)*(b-a)
      unless answer == (emit (previous c) c sample).length do throw <| IO.userError "rank"
      shapes := shapes+1
    IO.println s!"{c},{w},{a},{b},{b-a},{witnesses},{observations},{shapes}"
