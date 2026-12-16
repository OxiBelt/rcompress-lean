import RCompress.Formats.Deflate.Coupled.PairTax

open RCompress Deflate.Dynamic.Floor Deflate.Coupled.Pairs
def main : IO Unit := do
  IO.println "long,zero,legal,minimum,base,extra"
  for l in [2:6] do
    for z in [1:10] do
      let base := 2+8*l+z
      let mut count := 0
      let mut best := 1000
      for a in [1:8] do
        for b in [1:8] do
          for c in [1:8] do
            if area a + area b + area c > 128 then continue
            count := count+1
            best := min best ((pricesFor 0 l z).bill ⟨a,0,b,c⟩)
      unless base+(if z == 1 then 3 else 4) ≤ best do throw <| IO.userError "tax"
      IO.println s!"{l},{z},{count},{best},{base},{best-base}"
