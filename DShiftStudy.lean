import RCompress.Algorithms.Waves.ResidueShift

open RCompress LZ LZ.Wave Direct

namespace DShiftStudy

def test (k : Nat) : IO Unit := do
  let mut checks := 0
  let mut saved := 0
  let mut boundary := 0
  for n in (List.range' 1 (3*k+1))++[258,32768,2^32,2^80+k] do
    let r := Back.residual k n
    let a : Carry := ⟨5,k⟩
    let forward := charge a k (n-1)
    unless forward.used == r && forward.issued == a.issued+rounds k n do
      throw <| IO.userError "residue"
    for f in [:k+1] do
      let z := Back.mk 9 f
      let cost := rounds k (n-f)
      unless z.value forward == a.issued+z.price+cost &&
          rounds k n == cost + (if r ≤ f then 1 else 0) do throw <| IO.userError "shift"
      if r ≤ f then saved := saved+1
      if r == f then boundary := boundary+1
      checks := checks+1
  IO.println s!"{k},{checks},{saved},{boundary}"

end DShiftStudy

def main : IO Unit := do
  IO.println "capacity,shifts,saving_shifts,at_threshold"
  for k in (List.range' 1 16)++[24,32,48,63,64,127,128,255,256] do DShiftStudy.test k
