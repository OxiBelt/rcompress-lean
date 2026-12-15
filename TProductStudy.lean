import RCompress.Formats.Container.TileProducts

open RCompress RCompress.Container Tiles Tiles.Density

def main : IO Unit := do
  IO.println "fraction_bits,first_unit_interval,lower_numerator,upper_numerator,rows,columns"
  let a := ((List.range 1007).map fun n => (Row.power n).total).toArray
  for p in [1,4,8,16,32,48,64,80,96,128,160,192,200] do
    let mut found := false
    for m in [0:501] do
      let mut low := 8*2^p
      let mut high := 0
      for i in [m:m+4] do
        for j in [m:m+4] do
          let num := a[i+j]!*2^p
          let den := a[i]!*a[j]!
          low := min low (num/den)
          high := max high ((num+den-1)/den)
      if high ≤ low+1 then
        unless decide (Ratio.Square low high (2^p) m) do throw <| IO.userError "seed"
        if p == 200 then
          unless low == Ratio.left && high == Ratio.right do throw <| IO.userError "constant"
        found := true
        IO.println s!"{p},{m},{low},{high},4,4"
        break
    unless found do throw <| IO.userError "bound"
