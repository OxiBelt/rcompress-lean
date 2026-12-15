import RCompress.Formats.Zstd.Joint.DeferredLiterals

open RCompress LZ Zstd Joined Zstd.Seq Zstd.Quotient

namespace ZFoldStudy

def input (seed n : Nat) : List Token :=
  (List.range n).flatMap fun i =>
    let k := (seed*7+i*13)%41
    let w := (seed+i*5)%137+3
    List.replicate k (Token.lit (UInt8.ofNat i)) ++ [Token.copy ((seed*11+i*7)%512+1) w]

def test (seed n : Nat) : IO Unit := do
  let ts := input seed n ++ List.replicate (seed%4) (.lit 17)
  let mut wires := 0
  let mut bits := 0
  for p in [0,1,3,15,16,32,127,128,4095,8192] do
    let qs := Group.groups p ts
    let summary := Joined.finish p ts
    unless summary == tally qs && summary.count == n do throw <| IO.userError "tally"
    if n > 0 then
      let some (state,wire) := encodeChain defaults qs | throw <| IO.userError "chain"
      unless summary.state == project state && summary.bits == wire.length do
        throw <| IO.userError "bits"
      wires := wires+1
      bits := bits+wire.length
  let (s,b) := Joined.account ts
  unless b+8*(Group.pool ts).length+endCharge s == BitPath.score ts do
    throw <| IO.userError "end"
  IO.println s!"{seed},{n},{ts.length},{wires},{bits},{BitPath.score ts}"

end ZFoldStudy

def main : IO Unit := do
  IO.println "seed,sequences,tokens,encoded_chains,variable_bits,score"
  for n in [0,1,2,3,5,13,32,127,128] do
    for seed in [:6] do ZFoldStudy.test seed n
