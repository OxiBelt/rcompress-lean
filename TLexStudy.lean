import RCompress.Formats.Container.TradeOrder

open RCompress RCompress.Container Placement Trade

namespace TLexStudy

def grid (m : Nat) := (List.range m).flatMap fun x =>
  (List.range m).flatMap fun q => (List.range m).map fun r => Trade.Cost.mk x q r

def run (m : Nat) : IO Unit := do
  let xs := grid m
  let mut before := 0
  let mut up := 0
  let mut errors := 0
  let mut reverse := 0
  let mut tie := 0
  for a in xs do
    let mut best : Trade.Best := none
    let mut any := false
    for b in xs do
      best := pick best b
      any := any || decide (Less b a)
      unless cheaper best a == any do throw <| IO.userError "minimum"
      if a.available+b.bytes ≤ b.available+a.bytes then
        before := before+1
        let x := decide (Beats a b)
        let y := decide (Beats b a)
        unless x == (a.queue ≤ b.queue && decide (Less a b)) &&
            x == decide (Beats (Trade.flip a) (Trade.flip b)) do throw <| IO.userError "left"
        if x != decide (Less a b) then errors := errors+1
        if a.queue ≤ b.queue then
          up := up+1
          unless y == decide (Less (later b) (later a)) do throw <| IO.userError "right"
          if y then reverse := reverse+1
        if a == b then
          unless !x && !y do throw <| IO.userError "tie"
          tie := tie+1
  IO.println s!"{m},{xs.length},{before},{up},{reverse},{tie},{errors}"

end TLexStudy

def main : IO Unit := do
  IO.println "extent,costs,ordered,rising,right_dominates,ties,ignored_queue_errors"
  for m in [1,2,3,4,5,6,7,8] do TLexStudy.run m
