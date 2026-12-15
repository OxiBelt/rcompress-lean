import RCompress.Algorithms.Waves.QuotientPrices

open RCompress LZ LZ.Wave Rebase.Uniform

namespace WQuotStudy

def test (w r : Nat) : IO Unit := do
  let m : Mode := ⟨w,r⟩
  let mut yes := 0
  let mut denied := 0
  let mut small := 0
  let mut probes := 0
  let mut peak := 0
  for d in [1,2,3,5,9,13,31] do
    for n in [1,3,4,7,11,16,31,47,258,1024,131072,2^40+7] do
      let floor := rounds w n
      let g := curve m d n
      for b in [0,1,2,floor-1,floor,floor+1,floor+2,n/2,n] do
        let charge := least m d n b
        match charge with
        | none =>
          unless b < floor do throw <| IO.userError "impossible"
          denied := denied+1
        | some c =>
          unless d ≤ c && price m d c n ≤ b && g.fee (c/d) == price m d c n &&
              (c == d || b < price m d (c-1) n) do throw <| IO.userError "inverse"
          yes := yes+1
          peak := max peak c
        if n ≤ 16 && d ≤ 5 then
          let ts : List Token := [.copy d n]
          let top := max (2*w-2) d
          let found := Rebase.select w top ts [m] (fun _ => 1) b
          unless charge.getD (top+1) == found.1 do throw <| IO.userError "search"
          probes := probes+found.2
          small := small+1
  IO.println s!"{w},{r},{yes},{denied},{peak},{small},{probes}"

end WQuotStudy

def main : IO Unit := do
  IO.println "width,stages,feasible,impossible,max_minimum,cross_checks,search_probes"
  for w in [1,3,7,8,13,16,32,48,64] do
    for r in [:5] do WQuotStudy.test w r
