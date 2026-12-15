import RCompress.Algorithms.Waves.MatchWitness

open RCompress LZ LZ.Wave Joint.Standalone Deflate

namespace PExistingStudy

def data : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (data n).flatMap fun h => [0::h,1::h]

def test (n w : Nat) : IO Unit := do
  let mut cases := 0
  let mut lost := 0
  let mut missing := 0
  let mut overhead := 0
  for v in data n do
    let raw := Joint.Standalone.all [] v w 32768
    let thin := few [] v w 32768
    unless (raw.map Prod.fst).min? == (thin.map Prod.fst).min? do
      throw <| IO.userError "bit optimum"
    if !raw.all thin.contains then
      lost := lost+1
      for p in raw do
        if !thin.contains p then
          missing := missing+1
          let charges := (thin.filter (fun q => q.2 ≤ p.2)).map Prod.fst
          let some b := charges.min? | throw <| IO.userError "literal coverage"
          unless p.1 < b do throw <| IO.userError "dominance"
          overhead := max overhead (b-p.1)
    cases := cases+1
  IO.println s!"{n},{w},{cases},{lost},{missing},{overhead}"

end PExistingStudy

def main : IO Unit := do
  unless inflate 8 (Packed.block 64 saved) == some bytes do throw <| IO.userError "wire"
  IO.println "length,width,inputs,strict_losses,missing_prices,largest_penalty_bits"
  for n in [:11] do
    for w in [2,3,4,5,6,7,8] do PExistingStudy.test n w
