import RCompress.Formats.Zstd.Joint.PhysicalBlock

open RCompress LZ Zstd Zstd.Joined Stored

namespace ZBlockStudy

def test (id : Nat) (v : Bytes) (ts : List Token) : IO Unit := do
  let old : Tracks := {noTracks with repeats := ⟨12,8,4⟩}
  let o := Stored.Wire.offer old ts
  let next := Group.choose old v true o
  let raw := selectBlock true v
  let candidate := o.block true
  let size := o.payload.length
  let pass := decide (size ≤ 131072)
  let other := Block.read 131072 (candidate.bytes ++ [42])
  unless other == (if pass then some (candidate,[42]) else none) &&
      Block.read 131072 next.1.bytes == some (next.1,[]) &&
      next.1.bytes.length == 3+min size raw.payload.length &&
      next.2.repeats == (if size < raw.payload.length then o.next.repeats else old.repeats) do
    throw <| IO.userError "choice"
  IO.println s!"{id},{v.length},{size},{pass},{raw.payload.length},{next.1.kind},{next.1.bytes.length},{next.2.repeats.first}"

end ZBlockStudy

def main : IO Unit := do
  IO.println "case,source,offered,admitted,escape,kind,transmitted,repeat"
  for n in [0,1,2,31,32,4096,131068,131069,131072] do
    let v := (List.range n).map (fun i => UInt8.ofNat i)
    ZBlockStudy.test 0 v (v.map Token.lit)
  let cases := [List.replicate 7 (1 : UInt8),
    (List.range 25).map (fun i => UInt8.ofNat (i%4)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in cases.zipIdx do
    let r : Joined.Request := ⟨v,17,3,4,24⟩
    for x in Compact.boxes.search r do ZBlockStudy.test (id+1) v x.tokens
