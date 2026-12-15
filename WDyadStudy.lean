import RCompress.Algorithms.Waves.DyadicStorage

open RCompress RCompress.LZ.Wave.Local

def main : IO Unit := do
  IO.println "exponent,width,live_levels,rect_slots,slots,bits_saved_by_age,bytes,separate_width_payload,minus_one_payload"
  for r in ((List.range 21)++[31,32,48,63,64,128]) do
    let w := 2^r
    let d := r+2
    let cells := ((List.range d).map (horizon w)).sum
    let active := ((List.range d).filter fun j => horizon w j > 0).length
    let bits := ((List.range d).map fun j => horizon w j*Code.bits w j).sum
    let wide := active*(w-1)
    unless cells == Code.slots w d && cells == (r-1)*(w-1)-(2^(r-1)-1) &&
        bits == Code.payload w d && bits == cells*r && active == r-1 do
      throw <| IO.userError "columns"
    IO.println s!"{r},{w},{active},{wide},{cells},{(wide-cells)*r},{(bits+7)/8},{bits},{cells*r}"
