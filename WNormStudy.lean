import RCompress.Algorithms.Waves.NormalizedPrices

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WNormStudy

def bits (x : Nat) := if x == 0 then 0 else x.log2+1

def trial (r n mode : Nat) : IO Unit := do
  let menu := Profile.menu r
  let xs := (List.range n).map fun i => Op.back (1+(i*19+3)%13)
  let fee : Fee := fun m => mode*(1+m.stages)
  let peak := mode*(1+r)
  let w := bits peak
  let costs := weighted menu fee xs
  let price (t : Nat) := (((DP.readAt costs t).map DP.Path.cost).getD 0)
  let mut wraps := 0
  let mut trials := 0
  let mut errors := 0
  let mut equality := 0
  let mut q := Local.start (2^r) r menu
  for (op,i) in xs.zipIdx do
    q := Local.step q op
    for (m,k) in q.sizes do
      let x := price (i+1-k)
      let y := price i
      let a := Roll.difference (2^w) (y%2^w) (x%2^w)
      let b := Roll.difference (2^(w-1)) (y%2^(w-1)) (x%2^(w-1))
      let result := Roll.adjusted fee (BitVec.ofNat w y) (fun _ => BitVec.ofNat w x) (m,k)
      unless x ≤ y && y ≤ x+fee m && a == y-x &&
          result.map (y+·) == some (x+fee m) do throw <| IO.userError "discount"
      if y%2^w < x%2^w then wraps := wraps+1
      if w > 0 && b != a then errors := errors+1
      if y == x+fee m then equality := equality+1
      trials := trials+1
  IO.println s!"{r},{n},{mode},{peak},{w},{trials},{wraps},{equality},{errors}"

end WNormStudy

def main : IO Unit := do
  IO.println "r,length,rate,max_price,width,checks,wraps,tight,smaller_word_errors"
  for r in [:6] do
    for n in [0,1,2,7,16,65,256,1024] do
      for rate in [0,1,2,3,4,7,16] do WNormStudy.trial r n rate
