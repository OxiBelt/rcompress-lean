import RCompress.Formats.Container.OrderGaps

open RCompress RCompress.Container RCompress.Container.Placement RCompress.Container.Placement.Trade

namespace OGapStudy

def tags : List (Option Event) :=
  [none,some .before,some .after,some .other,some (.part .whole),some (.part .first),
    some (.part .middle),some (.part .last)]

def words : Nat → List (List (Option Event))
  | 0 => [[]]
  | k+1 => (words k).flatMap fun es => tags.map (·::es)

def check (k : Nat) : IO Unit := do
  let mut total := 0
  let mut valid := 0
  let mut blocked := 0
  let mut mistaken := 0
  for word in words k do
    let base := requires (word.filterMap id)
    for i in [0:k+1] do
      let a := word.take i
      let b := word.drop i
      let l := a.filterMap id
      let r := b.filterMap id
      let accepted := requires (l ++ [Event.other] ++ r ++ [Event.other])
      let next := base && localGap (l.getLast?.getD .other) (r.headD .other)
      let naive := base && localGap (a.getLast?.join.getD .other) (b.head?.join.getD .other)
      unless accepted == next do throw <| IO.userError "neighbors"
      total := total+1
      if accepted then valid := valid+1
      if base && !accepted then blocked := blocked+1
      if naive != accepted then mistaken := mistaken+1
  IO.println s!"{k},{total},{valid},{blocked},{mistaken}"

end OGapStudy

def main : IO Unit := do
  IO.println "events,positions,accepted,adjacency_refusals,physical_neighbor_errors"
  for k in [0:7] do OGapStudy.check k
