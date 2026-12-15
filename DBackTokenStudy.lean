import RCompress.Algorithms.Waves.ReverseTokens

open RCompress LZ LZ.Wave Direct

namespace DBackTokenStudy

def test (w id : Nat) (ts : List Token) : IO Unit := do
  let mut all := 0
  let mut split := 0
  let mut amount := 0
  let mut room := 0
  for c in [0,Rebase.required ts,16,31,64] do
    let up := Back.priceOf w c ts
    unless up == Back.summarize w (Shortcut.program c ts) &&
        up.price == Period.cost w c ts do throw <| IO.userError "price"
    if up.room > 0 then room := room+1
    amount := amount+up.price
    for i in [:ts.length+1] do
      let x := Back.priceOf w c (ts.drop i)
      unless Back.extend w c (ts.take i) x == up do throw <| IO.userError "compose"
      split := split+1
    for o in [1:w+1] do
      let a : Carry := ⟨11,o⟩
      unless up.value a == (Period.fold w c a ts).issued do throw <| IO.userError "projection"
      all := all+1
  IO.println s!"{w},{id},{amount},{room},{split},{all}"

end DBackTokenStudy

def main : IO Unit := do
  IO.println "width,case,closed_total,room_cases,splits,projections"
  let data : List (List Token) :=
    [[],[.lit 3],[.copy 3 23],[.copy 7 22,.copy 2 31,.copy 5 49],
     [.lit 5,.copy 3 27,.copy 11 23,.lit 9,.copy 2 31],
     List.replicate 16 (.copy 2 9),
     (List.range 40).map (fun i => if i%3 == 0 then .lit 4 else .copy (i%11+1) (i+3))]
  for w in [1,2,3,4,6,7,8,13,16,32,64,128] do
    for (ts,id) in data.zipIdx do DBackTokenStudy.test w id ts
