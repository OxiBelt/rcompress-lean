import RCompress.Formats.Deflate.XLocalModel

open RCompress Deflate Deflate.Describe Transpose

namespace XLocalStudy

def rates (d r : Nat) : Prices := fun i => if i = 16 then r else if i = 2 then 7 else d

def digits (n i : Nat) := (List.range n).map fun k => i / (3^k) % 3

def test (n : Nat) (rows : List (List Nat)) : IO Unit := do
  let mut edits := 0
  let mut improved := 0
  let mut danger := 0
  let mut best := 0
  for (xs,k) in rows.zipIdx do
    let a := Pulse.Flank.table xs
    for w in [:4] do
      for i in [:xs.length+1] do
        unless toLeft a i w == back w (xs.take i) && toRight a i w == span w (xs.drop i) do
          throw <| IO.userError "boundary"
    for (u,i) in xs.zipIdx do
      if u == 0 then continue
      let v := if u == 1 then 2 else 1
      let p := rates (1+k%7) (k/7%8)
      let q := single p a i u v
      let ys := xs.set i v
      unless q == (energy p ys : Int)-energy p xs &&
          Joint.group (batches xs) 0 == Joint.group (batches ys) 0 do
        throw <| IO.userError "shift"
      edits := edits+1
      if q < 0 then improved := improved+1
      if q > 0 then danger := danger+1
      best := max best q.natAbs
  IO.println s!"{n},{rows.length},{edits},{improved},{danger},{best}"

end XLocalStudy

def main : IO Unit := do
  IO.println "length,inputs,changes,lower,higher,max_absolute"
  for n in [:8] do XLocalStudy.test n ((List.range (3^n)).map (XLocalStudy.digits n))
  XLocalStudy.test 318 ((List.range 24).map fun k =>
    (List.range 318).map fun i => (i/(k+1))%3)
