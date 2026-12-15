import RCompress.Algorithms.Waves.BandExecution

open RCompress LZ LZ.Wave Rebase

namespace WConsumeStudy

def test (id : Nat) (ts : List Token) : IO Unit := do
  let h := (List.range 16).map UInt8.ofNat
  let p : Limits := ⟨64,3,258⟩
  let menu : List Mode := [⟨4,0⟩,⟨8,0⟩,⟨8,1⟩,⟨16,2⟩]
  let f : Fee := fun m => (m.width/4)+2*m.stages
  for b in [0,1,2,3,5,7,11,15] do
    let mut count := 0
    let mut ok := 0
    let mut feasible := 0
    let mut fallback := 0
    for credit in [0,4,15,128] do
      let expected := (LZ.decode p h ts).filter fun x => x.length ≤ credit
      let plain := Buffer.decode p h credit ts menu f credit p.window b
      unless plain == expected do throw <| IO.userError "scalar"
      if plain.isSome then fallback := fallback+1
      for available in [0,3,8,32,128] do
        for price in [0,2,4,7,12,32,256] do
          let value := Buffer.decode p h credit ts menu f price available b
          let amount := Buffer.consume Buffer.count p h credit ts menu f price available b 19
          let possible := if expected.isSome then
            (Delay.choose b ts menu f price (min p.window available)).isSome
            else false
          unless value.isSome == possible && value == (if possible then expected else none) &&
              amount == value.map (fun x => x.length+19) do throw <| IO.userError "output"
          count := count+1
          if value.isSome then ok := ok+1
          if expected.isSome then feasible := feasible+1
    IO.println s!"{id},{b},{count},{feasible},{ok},{fallback}"

end WConsumeStudy

def main : IO Unit := do
  IO.println "case,lag,calls,well_formed,read,fallback_success"
  let data : List (List Token) :=
    [[],[.lit 3],[.copy 1 12],[.lit 9,.copy 4 9,.copy 1 21],
     [.copy 8 27,.copy 5 9,.lit 7],[.copy 0 3],[.copy 1 (2^32)],[.copy 21 4]]
  for (ts,id) in data.zipIdx do WConsumeStudy.test id ts
