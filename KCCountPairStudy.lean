import RCompress.Formats.Deflate.Coupled.PairCounts

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Pairs
def main : IO Unit := do
  IO.println "gap,long,repeat,zero,short,cap,extra"
  for n in [:256] do
    let rs := gap n
    let l := rs.countP (fun r => r.symbol == 18)
    let r := rs.countP (fun v => v.symbol == 16)
    let j := rs.countP (fun v => v.symbol == 17)
    let z := j+rs.countP (fun v => v.symbol == 0)
    let cap := 138*l+6*r+z+9*j
    let extra := (rs.map (fun v => countBits v.symbol)).sum
    unless rs.length == l+r+z && (n == 0 || l+z > 0) && n ≤ cap &&
        extra == 7*l+2*r+3*j do throw <| IO.userError "plan"
    IO.println s!"{n},{l},{r},{z},{j},{cap},{extra}"
