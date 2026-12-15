import RCompress.Algorithms.Waves.DirectObjective

open RCompress LZ LZ.Wave Joint

namespace PObjStudy

def test (n w cap : Nat) : IO Unit := do
  let h : Bytes := [65]
  let mut raw : List (Solution Unit Unit) := []
  for k in [:n+1] do
    let tail := List.replicate (n-k) (Token.lit 65)
    let ts := if k == 0 then tail else Token.copy 1 k :: tail
    let amount := Direct.Period.cost w cap ts
    let code : Encoding Unit Unit := ⟨(),List.replicate ts.length (),ts.length⟩
    let r : Solution Unit Unit := ⟨ts,code,(ts.length,amount)⟩
    unless r.run w cap h == some (List.replicate n 65) do throw <| IO.userError "replay"
    raw := r::raw
  let prices := (raw.map Solution.price).eraseDups
  let best := prices.filter fun x => !prices.any (fun y => x != y && decide (Under y x))
  let rows := (Solution.order Unit Unit).prune raw
  let left := rows.map (fun x => x.price.1)
  let right := rows.map (fun x => x.price.2)
  unless best.length == rows.length && best.all (rows.map Solution.price).contains &&
      left.eraseDups.length == rows.length && right.eraseDups.length == rows.length &&
      rows.length ≤ n+1 do throw <| IO.userError "prune"
  IO.println s!"{n},{w},{cap},{raw.length},{prices.length},{rows.length}"

end PObjStudy

def main : IO Unit := do
  IO.println "length,width,ceiling,generated,costs,survivors"
  for n in [0,1,2,3,4,5,6,8,12,16,24,32] do
    for w in [1,2,3,4,8,16] do
      for cap in [1,2,4,8,16] do PObjStudy.test n w cap
