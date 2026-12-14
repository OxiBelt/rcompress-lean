import RCompress.Cost.AliasPremium

namespace RCompress.Deflate.Variant.Dual.Examples
open LZ Wire

def pattern (ws : List Nat) (k m : Nat) : List Token :=
  let lits := (ws.zipIdx).flatMap fun (n,i) => List.replicate n (Token.lit (UInt8.ofNat i))
  lits ++ List.replicate k (.copy 1 257) ++ List.replicate m (.copy 1 258)

def families := [("none",[]),("even",[1,1,1,1,1]),("small",[2,3,5,8]),
  ("powers",[1,2,4,8,16,32]),("tail",[1,2,3,5,8,13,21,34]),
  ("flat",List.replicate 128 1)]

def cases := [(0,0),(0,1),(1,1),(8,1),(17,1),(32,1),(64,1),(80,2),(128,8),(32,32)]

def grid : List (String × List Token) :=
  families.flatMap fun (name,ws) => cases.map fun (k,m) => (s!"{name}-{k}",pattern ws k m)

end RCompress.Deflate.Variant.Dual.Examples
