import RCompress.Formats.Container.PeakSummary

open RCompress RCompress.Container Placement Joint Stream.Pressure

namespace MPeakStudy

def source (n mode : Nat) : List Located :=
  Builder.rows <| (List.range n).flatMap fun i =>
    let v := Store.piece (List.replicate ((i*53+mode*31)%223) (UInt8.ofNat i))
    if mode == 0 then [v] else if mode == 1 then [.padding (i*27%127),v] else
      [v,.padding (if i == 3 then 2000 else 0)]

def direct (r : Reader) (xs : List Located) : Span := Id.run do
  let mut p := 0
  let mut f := 0
  for i in [:xs.length] do
    let some a := xs[i]? | continue
    p := max p (Trade.mass (xs.take i)+r.pay a.chunk)
    f := max f (Trade.mass (xs.drop i)+r.pay a.chunk)
  return ⟨Trade.mass xs,max p (Trade.mass xs),f⟩

def test (r : Reader) (tag n mode : Nat) : IO Unit := do
  let xs := source n mode
  let answer := direct r xs
  let mut cuts := 0
  for i in [:xs.length+1] do
    let a := xs.take i
    let b := xs.drop i
    let u := a.foldl (push r) empty
    let v := (b.map (slide 16384)).foldr (pop r) empty
    unless join u v == answer && u.past ≤ answer.past && v.future ≤ answer.future do
      throw <| IO.userError "composition"
    cuts := cuts+1
  unless xs.foldl (push r) empty == answer && xs.foldr (pop r) empty == answer do
    throw <| IO.userError "order"
  IO.println s!"{tag},{n},{mode},{xs.length},{cuts},{answer.mass},{answer.past},{answer.future}"

end MPeakStudy

def main : IO Unit := do
  IO.println "reader,rows,pattern,chunks,cuts,mass,accumulate,discharge"
  for (r,id) in [Reader.pocket,.fixed,.stream].zipIdx do
    for n in [0,1,4,8,32,97,256] do
      for mode in [:3] do MPeakStudy.test r id n mode
