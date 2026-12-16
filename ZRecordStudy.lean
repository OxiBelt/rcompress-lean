import RCompress.Formats.Zstd.Joint.StoredTariff

open RCompress LZ Wave.Alphabet Zstd Zstd.Joined Stored

namespace ZRecordStudy

def check (n k : Nat) (u : Bool) : IO Unit := do
  let pool := (List.range n).map (fun i => UInt8.ofNat (if u then 0 else i%2))
  let ts := pool.map Token.lit ++ List.replicate k (.copy 1 3)
  let f := single pool
  let (s,bits) := ts.foldr (fun t (s,b) =>
    let p := Stored.next f t s
    (p.1,p.2+b)) ((base f).empty,0)
  let total := bits + endCost f s
  let qs := if k = 0 then [] else
    {literals := n,offset := 4,length := 3 : Zstd.Sequence} :: List.replicate (k-1) ⟨0,4,3⟩
  let expected := (Quotient.tally qs).bits + 8*(Literals.store pool).length + overhead k
  unless s.lits == min n 4096 && s.seqs == min k 32512 && total == expected do
    throw <| IO.userError "ledger"
  if ts.length < 5000 then
    unless (base f).cost ts == expected && amount f ts == expected do
      throw <| IO.userError "charge"
  IO.println s!"{n},{k},{f},{s.lits},{s.seqs},{bits},{endCost f s},{total}"

end ZRecordStudy

def main : IO Unit := do
  IO.println "literal_count,copies,single,lit_key,seq_key,immediate,terminal,scaled"
  for (n,k) in [(0,0),(1,0),(2,1),(31,127),(32,128),(4095,2),(4096,2),(4097,2),
      (2,32511),(2,32512),(2,32513)] do
    for u in [true,false] do ZRecordStudy.check n k u
