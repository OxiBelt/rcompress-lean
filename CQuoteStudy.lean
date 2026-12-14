import RCompress.Cost.EarlyEntry
open RCompress Container Container.Access
namespace CQuoteStudy

def make (x y d : Nat) (body : Bytes) :=
  let copied := Pad.field d (body.length+5)++body
  Pad.field x 5++Pad.field y copied.length++copied

def verify (bs : Bytes) (charge : Nat) : IO Nat := do
  let src := (bs++[91,134,0,9,6,7]).toArray
  let s := Region.entire src
  let some (row,n) := staged s | throw <| IO.userError "entry"
  let some (fee,j) := quoteEntry s | throw <| IO.userError "estimate"
  let some (_,k) := s.probe hint 38 | throw <| IO.userError "width"
  unless row.charge == fee && fee == charge && n == bs.length && j == n &&
      k ≤ 38 && k ≤ n do throw <| IO.userError "price"
  return k

def trial (k : Nat) : IO Unit := do
  let mut inputs := 0
  let mut peak := 0
  let mut volume := 0
  let mut prefixTotal := 0
  for x in [1:10] do
    for y in [1:10] do
      for d in [1:10] do
        for f in [1:(if k == 0 then 2 else 10)] do
          let amount := if k == 0 then 5 else 128^f-1
          let size := if k == 0 then [] else Pad.field f amount
          let refs := if k == 3 then [0] else []
          let body := [2,UInt8.ofNat k]++size++refs++[0]
          let entry := make x y d body
          let used ← verify entry amount
          inputs := inputs+1
          peak := max peak used
          volume := volume+entry.length
          prefixTotal := prefixTotal+used
  IO.println s!"{k},{inputs},{peak},{volume},{prefixTotal}"

end CQuoteStudy

def main : IO Unit := do
  let long := Extreme.wire 9 Extreme.full
  unless (← CQuoteStudy.verify long (2^62)) == 38 do throw <| IO.userError "maximum"
  IO.println "codec,entries,max_consumed,wire,consumed"
  for k in [:4] do CQuoteStudy.trial k
