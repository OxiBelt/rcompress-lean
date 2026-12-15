import RCompress.Algorithms.Waves.CarryOrder

open RCompress LZ LZ.Wave Direct

namespace DOrderStudy

def test (w : Nat) : IO Unit := do
  let mut compared := 0
  let mut identical := 0
  let mut distinguished := 0
  let mut strict := 0
  let mut shorter := 0
  let mut tested := 0
  for i in [1:w+1] do
    for j in [1:w+1] do
      let a : Carry := ⟨7,i⟩
      let b : Carry := ⟨7,j⟩
      let xs := testWord (w-min i j)
      let one := (scan w a xs).issued
      let two := (scan w b xs).issued
      unless (decide (Better a b)) == decide (one ≤ two) do throw <| IO.userError "probe"
      if one == two then identical := identical+1 else distinguished := distinguished+1
      compared := compared+1
      for n in [0,1,2,3,5,8,11,16,24,32] do
        let ys := (List.range n).map fun k =>
          if k%4 == 2 then Op.byte 42 else Op.back ((7*k+n+k*k)%w+1)
        let x := scan w a ys
        let y := scan w b ys
        unless (i > j || x.issued ≤ y.issued) && x.issued ≤ y.issued+1 &&
            (decide (Better a (bump b))) && decide (Better x (bump y)) do
          throw <| IO.userError "future"
        if x.issued < y.issued then strict := strict+1
        if x.issued > y.issued then shorter := shorter+1
        tested := tested+1
  IO.println s!"{w},{compared},{identical},{distinguished},{tested},{strict},{shorter}"

end DOrderStudy

def main : IO Unit := do
  IO.println "width,pairs,identical,literal_separation,mixed_tests,first_lower,second_lower"
  for w in [1,2,3,4,5,7,8,11,16,32,64,128] do DOrderStudy.test w
