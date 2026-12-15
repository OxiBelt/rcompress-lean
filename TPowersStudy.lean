import RCompress.Formats.Container.TilePowers

open RCompress RCompress.Container Tiles.Density

def main : IO Unit := do
  IO.println "precision,small_checks,max_retained_bits,lower_present,exponent_gap,contains_target"
  for p in [32,64,96,128,144,148,150,152,154,156,158,160,162,176,192,208,224] do
    let mut peak := 0
    for k in [0:157] do
      let z := Band.repeatSquare p Ratio.left Ratio.right k
      peak := max peak (z.high.log2+1)
      if k ≤ 9 then
        unless z.low*2^z.exponent ≤ Ratio.left^(2^k) &&
            Ratio.right^(2^k) ≤ z.high*2^z.exponent do throw <| IO.userError "interval"
    let (live,lo,hi) := Band.record p Ratio.left Ratio.right 156
    let exact := live && lo == biasLo+200*2^156 && hi == biasHi+200*2^156
    let delta := if live then toString (hi-lo) else "lost"
    IO.println s!"{p},10,{peak},{live},{delta},{exact}"
