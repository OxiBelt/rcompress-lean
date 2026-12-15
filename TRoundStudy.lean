import RCompress.Formats.Container.TileRounding

open RCompress RCompress.Container Tiles Tiles.Density

def main : IO Unit := do
  IO.println "precision,small_cases,zero_lower,exact_counts,max_small_gap,large_cases,large_zeros,large_peak_bits,first_lost_power"
  let exact := List.range 257 ++ [512,1023,1024,1025,4096,8192,32768,262144]
  let samples := exact.map fun n => (n,(Row.power n).total)
  let powers := List.range 67
  for p in [0,2,4,8,16,24,32,48,64,80,96,128,160] do
    let mut lost := 0
    let mut sharp := 0
    let mut spanBits := 0
    for (n,value) in samples do
      let x := Interval.atSize p n
      let a := x.low.total*2^x.exponent
      let b := x.high.total*2^x.exponent
      unless a ≤ value && value ≤ b && x.high.total < 2^p+4 do
        throw <| IO.userError "bounds"
      if a == 0 then lost := lost+1
      else spanBits := max spanBits (b.log2-a.log2)
      if a == b then sharp := sharp+1
    let mut missing := 0
    let mut peak := 0
    let mut firstLost := "none"
    for i in powers do
      let x := Interval.atSize p (2^i)
      unless x.low.total ≤ x.high.total && x.high.total < 2^p+4 do
        throw <| IO.userError "limit"
      peak := max peak (x.high.total.log2+1)
      if x.low.total == 0 then
        if missing == 0 then firstLost := toString i
        missing := missing+1
    IO.println s!"{p},{samples.length},{lost},{sharp},{spanBits},{powers.length},{missing},{peak},{firstLost}"
