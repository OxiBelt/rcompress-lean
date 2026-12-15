import RCompress.Formats.Gzip.GExtraModel

open RCompress Gzip Gzip.Subfields

namespace GExtraStudy

/-- Enumerate possible cuts independently of the subfield reader. -/
def oracle : Nat → Bytes → List (List Subfield)
  | _,[] => [[]]
  | fuel+1,x::y::lo::hi::tail =>
    if y == 0 then [] else
      (List.range (tail.length+1)).flatMap fun i =>
        if i == lo.toNat + 256*hi.toNat then
          (oracle fuel (tail.drop i)).map (⟨x,y,tail.take i⟩::·)
        else []
  | _,_ => []

def words : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (words n).flatMap fun tail => [0::tail,1::tail,2::tail]

def extremes : IO Unit := do
  let suffix : Bytes := [203,4,0,0,0,0,0]
  for (m,d) in [(16382,3),(0,65531),(1,65527),(256,256)] do
    let xs := exampleOf m d
    let wire := emit xs
    unless read (wire++suffix) == some (xs,suffix) &&
        read (wire.dropLast) == none && wire.length == 2+4*(m+1)+d do
      throw <| IO.userError "extent"
  let bad : Bytes := bytes (exampleOf 16382 0)++[65,112,0]
  unless bad.length == 65535 && (parse bad).isNone && attempts bad == 16384 do
    throw <| IO.userError "worst"
  let none := parse [1,2,255,255] | throw <| IO.userError "missing"
  let f := Subfield.mk 0 255 [1,2,0]
  let g := Subfield.mk 65 112 []
  let xs := [f,g,f]
  unless read (emit xs++suffix) == some (xs,suffix) do throw <| IO.userError "order"

end GExtraStudy

def main : IO Unit := do
  GExtraStudy.extremes
  IO.println "length,inputs,accepted,records,payload"
  for n in [:11] do
    let mut accepted := 0
    let mut records := 0
    let mut payload := 0
    let all := GExtraStudy.words n
    for data in all do
      let found := parse data
      unless found.toList == GExtraStudy.oracle n data do throw <| IO.userError "oracle"
      if let some fields := found then
        unless bytes fields == data do throw <| IO.userError "identity"
        accepted := accepted+1
        records := records+fields.length
        payload := payload+mass fields
    unless all.length == 3^n do throw <| IO.userError "cases"
    IO.println s!"{n},{all.length},{accepted},{records},{payload}"
