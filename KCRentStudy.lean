import RCompress.Formats.Deflate.Coupled.RefinedRent

open RCompress Deflate.Dynamic.Floor Deflate.Coupled.Band

def main : IO Unit := do
  let mut all := #[]
  for a in [1:8] do
    for b in [1:8] do
      for c in [1:8] do
        for e in [1:8] do
          if area a+area b+area c+area e ≤ 128 then
            all := all.push (⟨a,b,c,e⟩ : Prices)
  IO.println "direct,repeat,long,zero,valid_prices,old_tax,sharp_tax,ways"
  for d in [1:11] do
    for r in [1:6] do
      for l in [1:5] do
        for z in [1:5] do
          let s : Totals := ⟨d,r,l,z⟩
          let old := min (d+r+l+z)
            (min (r+l+z+2) (min (d+l+z+2) (min (d+r+z+2) (d+r+l+2))))
          let exact := tax d r l z
          let bills := all.map s.bill
          let goal := d+3*r+8*l+z+exact
          unless bills.toList.min? == some goal && old ≤ exact do
            throw <| IO.userError "tax"
          IO.println s!"{d},{r},{l},{z},{all.size},{old},{exact},{bills.count goal}"
