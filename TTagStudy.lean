import RCompress.Formats.Container.TileBlockQueue

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

def basic (d : Nat) := if d ≤ 1 then 0 else (d-1).log2+1

def main : IO Unit := do
  let tail : Wire.Bits := [false,true,true,false]
  IO.println "depth,population,joint_bits,separate_bits,accepted,unused,short"
  for d in [0,1,2,3,4,5,6,7,8,9,16,22,31,32,44,45,63,64,90,91,127,128] do
    let w := Tiles.Blocks.Restart.width d
    let mut hits := 0
    let mut rejects := 0
    let mut short := 0
    for i in [:2^w] do
      let bits := Wire.low w i
      let parsed := readTag d (bits++tail)
      if i < d*(d+1)/2 then
        let some (tag,r) := parsed | throw <| IO.userError "index"
        unless tag.blocks ≤ d && tag.starts < tag.blocks && r == tail &&
            tag.number == i && writeTag d tag == bits do throw <| IO.userError "code"
        hits := hits+1
        if w > 0 then
          unless (readTag d bits.dropLast).isNone do throw <| IO.userError "short"
          short := short+1
      else
        unless parsed.isNone do throw <| IO.userError "outside"
        rejects := rejects+1
    IO.println s!"{d},{triangle d},{w},{2*basic d},{hits},{rejects},{short}"
