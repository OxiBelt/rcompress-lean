import RCompress.Cost.ExpansionCount

open RCompress Deflate Deflate.Dynamic Deflate.Describe

namespace DZShapeStudy

def extend (p : Prices) (w : Nat) : Bool → Nat → Nat → List Nat
  | _,_,0 => [0]
  | _,0,_+1 => []
  | seed,limit+1,k+1 =>
    let words := available p (Number.prior w seed) w (k+1)
    (words.flatMap fun r =>
      (extend p w true limit (k+1-r.count)).map (charge p r + ·)).eraseDups

def tariff (w mask : Nat) : Prices := fun i =>
  if i == w then (if mask.testBit 0 then 6 else 0)
  else if i == 16 then (if mask.testBit 1 then 2 else 0)
  else if i == 17 then (if mask.testBit 2 then 3 else 0)
  else if i == 18 then (if mask.testBit 3 then 1 else 0)
  else 0

def study (w mask : Nat) (seed : Bool) : IO Unit := do
  let p := tariff w mask
  let mut possible := 0
  let mut tuples := 0
  let mut totals := 0
  let mut peak := 0
  for n in [:15] do
    let expected := extend p w seed n n
    let got := Number.costs p w seed n
    let all := Number.table p w seed n
    let result := (piece p (Number.prior w seed) w n).map Quote.price
    unless got.all (expected.contains ·) && expected.all (got.contains ·) && got.min? == result do
      throw <| IO.userError s!"set {w} {mask} {seed} {n}"
    if !all.isEmpty then possible := possible+1
    tuples := tuples+all.length
    totals := totals+expected.length
    peak := max peak all.length
    for c in all do
      let rs := Number.render w n c
      let mut prev := Number.prior w seed
      let mut remain := n
      for r in rs do
        unless (available p prev w remain).contains r do throw <| IO.userError "command"
        remain := remain-r.count
        prev := some w
      unless remain == 0 && rs.length == c.calls && Number.tally rs == c &&
          cost p rs == Number.bill p w c do throw <| IO.userError "rebuild"
  IO.println s!"{w},{seed},{mask},{possible},{tuples},{totals},{peak}"

end DZShapeStudy

def main : IO Unit := do
  IO.println "value,seed,mask,feasible_lengths,tuples,prices,peak"
  for w in [0,7] do
    for seed in [false,true] do
      for mask in [:16] do DZShapeStudy.study w mask seed
