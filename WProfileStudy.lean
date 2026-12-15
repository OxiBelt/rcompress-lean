import RCompress.Algorithms.Waves.WaveProfiles

open RCompress RCompress.LZ LZ.Wave LZ.Wave.Profile
namespace WProfileStudy

def supported (points : List Price) (x : Price) : Bool :=
  (List.range 33).any fun a =>
    (List.range 33).any fun b =>
      a+b > 0 && points.all fun y => weighted a b x ≤ weighted a b y

def tests (n : Nat) : List (String × List Op) :=
  [("one",run n),("three",List.replicate n (.back 3)),("open",List.replicate n (.back 64)),
    ("pairs",(List.range n).map fun i => if i%2 == 0 then .byte 1 else .back 1),
    ("mixed",(List.range n).map fun i => .back ((i*47+3)%7+1))]

def report (name : String) (xs : List Op) (r : Nat) (peak : Bool) : IO Unit := do
  let charges := profile (pair peak) r xs
  unless (charges.map Prod.fst).eraseDups.length == charges.length &&
      (charges.map Prod.snd).eraseDups.length == charges.length &&
      (!peak || charges.length ≤ r+1) do throw <| IO.userError "capacity"
  for x in charges do
    let ok := supported charges x
    if !peak && r == 2 && name == "one" && xs.length == 4 && x == (3,1) then
      if ok then throw <| IO.userError "support"
    IO.println s!"{name},{xs.length},{2^r},{peak},{x.1},{x.2},{ok}"

end WProfileStudy

def main : IO Unit := do
  IO.println "source,bytes,width,stage_peak,issues,stages,weighted_0_to_32"
  for r in [1:5] do
    for n in [4,7,8,16,23,32] do
      for (name,xs) in WProfileStudy.tests n do
        for peak in [true,false] do WProfileStudy.report name xs r peak
