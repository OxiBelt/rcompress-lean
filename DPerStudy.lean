import RCompress.Formats.Deflate.DPerModel

open RCompress Deflate Deflate.Describe
namespace DPerStudy

def trial (d r : Nat) : IO Unit := do
  let p := fun i : Nat => if i = 16 then r else if i = 8 then d else 0
  let table := suffixes p 8 317
  let mut success := 0
  let mut saved := 0
  let mut worst := 0
  let mut tail := 0
  for m in [:318] do
    let oracle := (Table.get table m).map fun q => q.price+d
    let check := if d == 0 then none else oracle
    let fast := Pulse.price d r m
    let exact := Number.rate p 8 false (m+1)
    unless fast == check && fast == exact do throw <| IO.userError "price"
    if let some x := fast then
      success := success+1
      let greedy := d + m/6*Pulse.cost d r 6 + m%6*d
      unless x ≤ greedy do throw <| IO.userError "best"
      if x < greedy then
        saved := saved+greedy-x
        worst := max worst (greedy-x)
        if m%6 < 3 then tail := tail+1
  IO.println s!"{d},{r},{success},{saved},{worst},{tail}"

end DPerStudy

def main : IO Unit := do
  IO.println "direct,repeat_width,enabled,saved_over_floor,worst,small_tail_wins"
  for d in [:8] do
    for r in [:8] do DPerStudy.trial d r
