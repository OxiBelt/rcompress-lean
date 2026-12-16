import RCompress.Formats.Deflate.Coupled.DetailedCensus

open RCompress Deflate Deflate.Dynamic Deflate.Dynamic.Floor Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "symbol,extra,previous,slots,active,nonlong_capacity,longs,extra_charge"
  for sym in [:19] do
    for e in [:2^countBits sym] do
      for prior in [0,4] do
        let r : Dynamic.Run := ⟨sym,e⟩
        let s : Totals :=
          if sym = 0 ∨ sym = 17 then {zeros := 1}
          else if sym = 16 then {repeats := 1}
          else if sym = 18 then {longs := 1}
          else {direct := 1}
        let j := if sym = 17 then 1 else 0
        let w := r.value (some prior)
        let q := quota s j
        let a := if w = 0 then 0 else r.count
        unless r.count ≤ q+138*s.longs && a ≤ s.direct+6*s.repeats &&
            3*j+2*s.repeats+7*s.longs == countBits sym do
          throw <| IO.userError "tile"
        IO.println s!"{sym},{e},{prior},{r.count},{a},{q},{s.longs},{3*j}"
