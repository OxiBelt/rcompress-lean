import RCompress.Formats.Deflate.JointCompact

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FCompactStudy

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let r : Request := ⟨[0,1,0,1],v,17,10,w,cap⟩
  let mut original := 0
  let mut current := 0
  let mut before := 0
  let mut after := 0
  let tab := build coding r.work.restricted w r.work.cap v.length
  for i in [r.history.length:r.work.input.size] do
    let raw := Sweep.edges r i
    let kept := Compact.edges r i
    let price := fun ts => (ts : List Token).map (fun t =>
      (fetch r.work.input.size tab (i+t.size)).length)
    unless kept.all raw.contains && kept.length ≤ raw.length do throw <| IO.userError "sublist"
    let available := Joint.admitted r.work.restricted r.work.cap i
    let test := Test.flat fixedPrice 10
    unless available.all (fun t => kept.any (fun u => test.usable w cap u t)) do
      throw <| IO.userError "replacement"
    original := original+raw.length
    current := current+kept.length
    before := before+(price raw).sum
    after := after+(price kept).sum
  IO.println s!"{id},{w},{cap},{original},{current},{before},{after}"

end FCompactStudy

def main : IO Unit := do
  IO.println "case,width,cap,untrimmed,trimmed,before_proposals,after_proposals"
  let data : List Bytes := [[],Joint.Standalone.bytes,List.replicate 32 1,
    (List.range 48).map (fun i => UInt8.ofNat (i%3)),
    (List.range 56).map (fun i => UInt8.ofNat ((i+i/7)%4))]
  for (v,id) in data.zipIdx do
    for w in [1,3,4,6,8,12,16] do
      for cap in [2*w-2,32768] do FCompactStudy.test v id w cap
