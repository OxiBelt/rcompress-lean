import RCompress.Formats.Zstd.Reverse.CommandFloor

open RCompress Zstd Zstd.Quotient Zstd.Seq Zstd.Backward

def main : IO Unit := do
  IO.println "ll_state,ml_state,probes,min_bits,ties,of_code,ll_code,ml_code"
  for l in [:4] do
    for m in [:3] do
      let mut probes := 0
      let mut best := 100
      let mut ties := 0
      let mut first := (0,0,0)
      for i in [:litBands.length] do
        for j in [:matchBands.length] do
          for k in [:18] do
            let (next,fee) := applySymbols ⟨i,k,j⟩ ⟨l,m⟩
            unless next.ll < 4 && next.ml < 3 do throw <| IO.userError "range"
            let price := k+fee
            probes := probes+1
            if price < best then
              best := price
              first := (k,i,j)
              ties := 1
            else if price == best then ties := ties+1
      unless best ≥ 13 do throw <| IO.userError "floor"
      let (k,i,j) := first
      IO.println s!"{l},{m},{probes},{best},{ties},{k},{i},{j}"
  for n in [:257] do
    let z := tally (Floor.witness n)
    unless z.bits == 13*n && z.count == n+1 do throw <| IO.userError "equality"
