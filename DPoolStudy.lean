import RCompress.Core.WeightedNumbering

open RCompress Weighted
namespace DPoolStudy

def trial (name : String) (ws : List Nat) (cap : Nat) : IO Unit := do
  let cache := prepare ws cap
  let total := count ws cap
  let mut checked := 0
  if cap ≤ 20 then
    let rows := enumerate ws cap
    unless rows.length == total do throw <| IO.userError "size"
    for (xs,i) in rows.zipIdx do
      unless rank ws cap xs == i && lookup cache ws 0 xs == i &&
          restore cache ws 0 cap i == xs && unrank ws cap i == xs do throw <| IO.userError "inverse"
      checked := checked+1
  else
    for i in [:129] do
      let idx := (total-1)*i/128
      let xs := restore cache ws 0 cap idx
      unless lookup cache ws 0 xs == idx && xs.length == ws.length do
        throw <| IO.userError "sample"
      checked := checked+1
  let slots := (cache.map Array.size).sum
  unless slots == (ws.length+1)*(cap+1) do throw <| IO.userError "space"
  IO.println s!"{name},{cap},{ws.length},{total},{(total-1).log2+1},{slots},{checked}"

end DPoolStudy

def main : IO Unit := do
  IO.println "prices,budget,arity,states,bits_at_least_one,table_words,checked"
  for (label,ws) in [("unit",[1,1,1]),("run",[1,8,9,4,5,6,6]),("gap",[1,9,10,5,6,7,6])] do
    for n in [0,4,8,16,20,256,286,318,319] do
      DPoolStudy.trial label ws n
