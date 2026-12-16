import RCompress.Formats.Deflate.Coupled.GapPrice

open RCompress Deflate.Coupled.Pairs

def relaxed (i : Nat) : Nat := Id.run do
  let mut best := 100
  for (r,z,j,fee) in [(0,0,0,92),(0,1,0,96),(0,1,1,99),(0,2,0,98),
      (0,3,0,99),(1,0,0,98)] do
    for l₁ in [:3] do
      for r₁ in [:r+1] do
        for z₁ in [:z+1] do
          for j₁ in [:j+1] do
            let l₂ := 2-l₁
            let z₂ := z-z₁
            if j₁ > z₁ || j-j₁ > z₂ then continue
            if (i > 0 && l₁+z₁ == 0) || (255-i > 0 && l₂+z₂ == 0) then continue
            if i ≤ 138*l₁+6*r₁+z₁+9*j₁ && 255-i ≤ 138*l₂+6*(r-r₁)+z₂+9*(j-j₁) then
              best := min best fee
  return best

def main : IO Unit := do
  IO.println "literal,relaxed,constructed,exact"
  for i in [:256] do
    let m := relaxed i
    let x := UInt8.ofNat i
    let w := (model x).bitCount [.lit x]
    unless m == cost i && w == m do throw <| IO.userError "profile projection"
    IO.println s!"{i},{m},{w},true"
