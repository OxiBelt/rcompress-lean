import RCompress.Formats.Zstd.Reverse.DeferredEquation

open RCompress LZ Zstd Backward Backward.Deferred

def tokens (n k : Nat) : List Token :=
  List.replicate n (.lit 0) ++ (List.range k).map fun i =>
    Token.copy (1+(i*7)%16) (3+i%7)

def main : IO Unit := do
  IO.println "literals,copies,uniform,old,removed,settled,open_bits,new,bytes"
  for n in [16,31,32,33,4095,4096] do
    for k in [0,1,2,3,4,126,127,128,129] do
      for u in [false,true] do
        let ts := tokens n k
        let old := Joined.Stored.amount u ts
        let deduction := explicitCost ts
        let paid := (report ts).paid
        let openBits := due (Deferred.pending ts) initial 0
        let new := bill u initial ts
        unless old+paid+openBits == new+deduction && settle u initial ts == new do
          throw <| IO.userError "exchange"
        IO.println s!"{n},{k},{u},{old},{deduction},{paid},{openBits},{new},{new/8}"
