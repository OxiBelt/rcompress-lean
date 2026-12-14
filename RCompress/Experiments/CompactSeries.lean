import RCompress.Experiments.CompactBlocks
import RCompress.Formats.Zstd.ProjectionExact

namespace RCompress.Zstd.Compact.Cases
open Wire

def extra (index : Nat) : Bytes :=
  let data := [128,0,128,1,UInt8.ofNat index]
  little 4 (0x184d2a50+index%16) ++ little 4 data.length ++ data

def envelope (body : Bytes) (n : Nat) (unused : Bool) : Bytes :=
  let r : RawHeader := ⟨⟨3,true,unused,false,3⟩,0,0,n⟩
  r.bytes++body++little 4 (XXH.checksum (List.replicate n 0))

/-- A setup block supplies a fresh book for reuse. The skip payload
    deliberately contains byte patterns resembling the count aliases. -/
def pair (k n q : Nat) (four unused : Bool) : Option (Bytes × Bytes × Bytes) := do
  let catalogue := choices k n q four true
  let long ← catalogue.getLast?
  let short ← catalogue.head?
  let setup ← (choices 2 6 0 true false).head?
  let before := if k == 3 then setup.bytes else []
  let length := n+3*q+(if k == 3 then 6 else 0)
  let finish (b : Block) := extra n ++ envelope (before++b.bytes) length unused ++ extra q
  return (finish long,finish short,List.replicate length 0)

end RCompress.Zstd.Compact.Cases
