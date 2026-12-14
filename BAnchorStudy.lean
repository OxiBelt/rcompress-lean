import RCompress.Cost.GapMinimum
import RCompress.Cost.GapList
import Std.Data.HashSet.Basic

open RCompress.Brotli.Common
namespace BAnchorStudy

def changes (i : Nat) : List Nat :=
  (List.range' (i+1) (62-i)).map fun j =>
    (2^j-16)-(2^i-16)

def row (i : Nat) : IO Unit := do
  let options := changes i
  let mut calls := 0
  for c in options do
    unless 2^(origin c) + c == 2^upper c && origin c == i do
      throw <| IO.userError "inverse"
    for cap in [c-1,c,c+1] do
      let all := options.filter (· ≤ cap)
      unless all == gaps i cap && all.getLast?.getD 0 == greatest i cap do
        throw <| IO.userError "range"
      calls := calls+1
  IO.println s!"{i},{options.length},{calls},{options.head?.getD 0},{options.getLast?.getD 0}"

def verify : IO Unit := do
  let all := (List.range' 10 52).flatMap changes
  let cuts := 1::(all.flatMap (fun v => [v-1,v,v+1]))
  let patterns := (List.range 54).map Anchor.restore
  let mut seen : Std.HashSet (List Bool) := {}
  for a in patterns do
    let values := cuts.map fun c => a.accepts c
    seen := seen.insert values
    let ref := match a with
      | .blocked => fun _ => false
      | .free => fun _ => true
      | .atLevel i => (changes i).contains
    unless values == cuts.map ref do throw <| IO.userError "decision"
  unless seen.size == 54 && all.eraseDups.length == 1378 do throw <| IO.userError "collision"
  for a in patterns do
    for b in patterns do
      let both := a.intersect b
      for c in all do
        unless both.accepts c == (a.accepts c && b.accepts c) do
          throw <| IO.userError "intersection"

end BAnchorStudy

def main : IO Unit := do
  BAnchorStudy.verify
  IO.println "old,legal,caps,first,last"
  for i in [10:62] do BAnchorStudy.row i
