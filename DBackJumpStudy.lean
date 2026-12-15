import RCompress.Algorithms.Waves.ReverseJump

open RCompress LZ LZ.Wave Direct

namespace DBackJumpStudy

def test (w : Nat) : IO Unit := do
  let mut cases := 0
  let mut visits := 0
  let mut projections := 0
  let mut same := 0
  let mut reduced := 0
  let mut merged := 0
  for d in [1:w+2] do
    for c in [d,w,2*d,2*w,4*w] do
      let early := min w d
      let k := Period.steady w c d
      for n in [0,1,d-1,d,d+1,k,k+1,2*k,2*k+1,33,258] do
        let ops := Shortcut.copy c d n
        for room in [:w] do
          let z : Back := ⟨5,room⟩
          let combined := Back.copy w c d n z
          let rolled := ops.foldr (fun x b => Back.insert (capacity w x) b) z
          unless combined == rolled do throw <| IO.userError "prepend"
          if combined.price == z.price then same := same+1
          if combined.room > 0 then merged := merged+1
          if early < k then reduced := reduced+1
          for o in [1:w+1] do
            let a : Carry := ⟨3,o⟩
            let quote := z.value (Period.transfer w c d n a)
            unless combined.value a == quote do throw <| IO.userError "dual"
            projections := projections+1
          cases := cases+1
          visits := visits+n
  IO.println s!"{w},{cases},{visits},{projections},{same},{merged},{reduced}"

end DBackJumpStudy

def main : IO Unit := do
  IO.println "width,cases,operand_visits,projections,no_increase,room_positive,capacity_change"
  for w in [1,2,3,4,5,7,8,11,16,24,32] do DBackJumpStudy.test w
