import RCompress.Algorithms.Waves.ModePruning

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WPruneStudy

def rows : Nat → List Ages
  | 0 => [[]]
  | n+1 =>
    let more := rows n
    (List.range 5).flatMap fun k => more.map ((Mode.mk 4 n,k)::·)

def trial (n : Nat) (equal : Bool) : IO Unit := do
  let f : Fee := fun m => if equal then m.stages/2 else m.stages
  let mut inputs := 0
  let mut total := 0
  let mut kept := 0
  let mut active := 0
  let mut maxSize := 0
  let mut wins := 0
  for data in rows n do
    let xs := data.reverse
    let reduced := Skip.keep 0 xs
    let old := xs.filter (·.2 > 0)
    for y in old do
      unless reduced.any (fun x => f x.1 ≤ f y.1 && y.2 ≤ x.2) do throw <| IO.userError "coverage"
    if !equal then
      for y in reduced do
        let cost := fun x : Skip.Item => f x.1 + Skip.testPrice f y x.2
        unless xs.all (fun x => x == y || cost y < cost x) do throw <| IO.userError "necessary"
    unless reduced.length ≤ min n 4 do throw <| IO.userError "limit"
    if reduced.length < old.length then wins := wins+1
    total := total+xs.length
    active := active+old.length
    kept := kept+reduced.length
    maxSize := max maxSize reduced.length
    inputs := inputs+1
  IO.println s!"{n},{equal},{inputs},{total},{active},{kept},{maxSize},{wins}"

end WPruneStudy

def main : IO Unit := do
  IO.println "modes,tied_prices,vectors,entries,positive,retained,max_row,strict_reductions"
  for n in [:8] do
    for ties in [false,true] do WPruneStudy.trial n ties
