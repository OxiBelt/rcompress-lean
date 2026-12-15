import RCompress.Formats.Deflate.ExchangePairs

open RCompress Deflate Deflate.Describe Transpose
namespace XPairStudy

def test (n : Nat) (rows : List (List Nat)) (positions : List Nat) : IO Unit := do
  let mut tested := 0
  let mut fail := 0
  let mut sign := 0
  let mut cross := 0
  for (xs,k) in rows.zipIdx do
    let p := Cases.rates k
    let a := Pulse.Flank.table xs
    let some original := Joint.total p (batches xs) | throw <| IO.userError "reference"
    for i in positions do
      for j in positions do
        if j ≤ i then continue
        let u := xs[i]!
        let v := xs[j]!
        if u == 0 || v == 0 || u == v then continue
        let ys := swap xs i j u v
        let predicted := pair p a i j u v
        let naive := single p a i u v + single p a j v u
        let some actual := Joint.total p (batches ys) | throw <| IO.userError "altered"
        unless predicted == (actual:Int)-original &&
            Joint.group (batches xs) 0 == Joint.group (batches ys) 0 do
          throw <| IO.userError "price"
        tested := tested+1
        if naive != predicted then fail := fail+1
        if (naive < 0 && predicted > 0) || (naive > 0 && predicted < 0) then sign := sign+1
        if i < 286 && 286 ≤ j then cross := cross+1
  IO.println s!"{n},{rows.length},{tested},{fail},{sign},{cross}"

end XPairStudy

def main : IO Unit := do
  IO.println "length,inputs,swaps,naive_errors,sign_reversals,crossing"
  for n in [2:8] do XPairStudy.test n (Cases.grid n) (List.range n)
  XPairStudy.test 318 ((List.range 16).map Cases.across) (List.range' 281 10)
