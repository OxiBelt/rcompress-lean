import RCompress.Algorithms.Waves.TransferEquivalence

open RCompress LZ LZ.Wave Direct Shape

namespace PEquivStudy

def test (w : Nat) : IO Unit := do
  let mut comparisons := 0
  let mut bad := 0
  let mut profileChecks := 0
  let mut suffixes := 0
  let mut immediate := 0
  for cap in [w,2*w] do
    for d in [1:cap+1] do
      for e in [1:cap+1] do
        for n in [1,3,4,w,w+1,2*w,33] do
          let ok := Shape.check w cap n d e
          let profile := (List.range w).all fun r =>
            let z : Back := ⟨2,r⟩
            decide (Back.Better (Back.copy w cap d n z) (Back.copy w cap e n z))
          unless profile == ok do throw <| IO.userError "summary"
          profileChecks := profileChecks+w
          comparisons := comparisons+1
          if !ok then
            let mut found := false
            for i in [1:w+1] do
              let x := act w cap n d i
              let y := act w cap n e i
              if decide (Better x y) then continue
              let k := if y.issued < x.issued then 0 else w-y.used
              let word := testWord k
              unless (scan w y word).issued < (scan w x word).issued do
                throw <| IO.userError "witness"
              if k == 0 then immediate := immediate+1 else suffixes := suffixes+1
              found := true
              break
            unless found do throw <| IO.userError "counterexample"
            bad := bad+1
  IO.println s!"{w},{comparisons},{profileChecks},{bad},{immediate},{suffixes}"

end PEquivStudy

def main : IO Unit := do
  IO.println "width,cases,profile_domain,rejected,immediate,needs_literals"
  for w in [1,2,3,4,5,6,7,8,11,12,16,24] do PEquivStudy.test w
