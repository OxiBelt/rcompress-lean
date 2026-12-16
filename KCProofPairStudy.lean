import RCompress.Formats.Deflate.Coupled.ResidualBounds

open RCompress Deflate.Dynamic.Floor Deflate.Coupled.Pairs
def main : IO Unit := do
  IO.println "r,l,z,j,minimum,capacity"
  for r in [:4] do
    for l in [2:4] do
      for z in [:9] do
        let mut best := 1000
        for one in [1:8] do
          for rep in [:8] do
            if (r == 0) != (rep == 0) then continue
            for big in [1:8] do
              for digitPrice in [:8] do
                if (z == 0) != (digitPrice == 0) then continue
                if area one+area rep+area big+area digitPrice > 128 then continue
                best := min best (74+(pricesFor r l z).bill ⟨one,rep,big,digitPrice⟩)
        for j in [:z+1] do
          let price := best+3*j
          if price ≥ 100 then continue
          let q := 6*r+z+9*j
          unless l == 2 && ((r == 1 && z == 0 && price ≥ 98) ||
              (r == 0 && q ≤ 10 && (price ≥ 99 || q ≤ 2) &&
                (price ≥ 98 || q ≤ 1) && (price ≥ 96 || q == 0))) do
            throw <| IO.userError "residual"
          IO.println s!"{r},{l},{z},{j},{price},{q}"
