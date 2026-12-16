import RCompress.Formats.Zstd.Joint.StoredPrice

open RCompress LZ LZ.Wave.Alphabet Zstd Zstd.Joined Stored

namespace ZPaymentStudy

def run (n k tail : Nat) : IO Unit := do
  let v := (List.range n).map (fun i => UInt8.ofNat (i%3))
  let ts := v.map Token.lit ++ List.replicate k (.copy 1 3) ++
    List.replicate tail (.lit 0)
  let some src := LZ.decode Group.limits [] ts | throw <| IO.userError "invalid stream"
  let b := (base (single src)).cost ts
  let wire := body ts
  unless measured ts == wire.length && b/8 == wire.length &&
      b == amount (single src) ts do throw <| IO.userError "wrong stored size"
  IO.println s!"{n},{k},{tail},{src.length},{single src},{b},{wire.length},{b%8}"

end ZPaymentStudy

def main : IO Unit := do
  IO.println "leading,copies,trailing,decoded,single,scaled,stored,residue"
  ZPaymentStudy.run 0 0 0
  for n in [1,2,15,16,23,24,31,32,63,64] do
    for k in [0,1,2,3,4,5,6,7,8,9,127,128] do
      ZPaymentStudy.run n k (k%3)
