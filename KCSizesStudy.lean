import RCompress.Formats.Deflate.Coupled.CapacityCases

open RCompress Deflate.Dynamic.Floor Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "min_width,budget,direct,repeat,long,zero,short,least,nonlong"
  for t in [1:5] do
    let b := 19+4*t
    let k := 2^t
    for d in [1:b-15] do
      for r in [:7] do
        for l in [2:5] do
          for z in [:20] do
            let s : Totals := ⟨d,r,l,z⟩
            let v := d+6*r
            if v < k || (t > 1 && v < 2*k && z == 0 && l < 3) then continue
            let fee := if r > 0 && z > 0 then tax d r l z else
                if r+z == 0 then 0 else min (d+l) (r+z+min d l)
            let least := d+3*r+8*l+z+fee
            if least > b then continue
            for j in [:z+1] do
              if least+3*j > b then continue
              let q := quota s j
              unless l == 2 && q ≤ 25 && (d == 1 || q ≤ 17 ||
                  (k == 8 && ((z == 0 && q ≤ 24) || (j == z && q ≤ 18)))) do
                throw <| IO.userError "capacity"
              IO.println s!"{t},{b},{d},{r},{l},{z},{j},{least+3*j},{q}"
