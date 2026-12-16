import RCompress.Formats.Zstd.Templates.Schedule.Robust.RegretCases

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "origin,fee,n,decisions,worst,bound,attained,zeroLoss"
  for a in ([0,2,5,10,19,32,50,79,122,188,240] : List Origin) do
    let k := credit (some a)
    for n in [1,2,3,5] do
      let mut worst := 0
      let mut exact := 0
      let mut clear := 0
      for gain in [:17] do
        let js := List.replicate n (Job.mk (12+gain) 12 [a])
        let q := decideBatch none js
        unless q.risk ≤ k/2 && exhaustive none js == some q.risk do throw <| IO.userError "bound"
        worst := max worst q.risk
        if q.risk == k/2 then exact := exact+1
        if q.risk == 0 then clear := clear+1
      IO.println s!"{a.val},{k},{n},17,{worst},{k/2},{exact},{clear}"
  unless (predict [midpoint]).risk == 7 && (predict [Tie.xs]).risk == 0 &&
      installed [Tie.xs] == some 240 do throw <| IO.userError "attainment"
