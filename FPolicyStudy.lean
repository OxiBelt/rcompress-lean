import RCompress.Formats.Deflate.JointBandSearch

open RCompress LZ LZ.Wave Deflate Deflate.JointFixed Joint

namespace FPolicyStudy

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let h : Bytes := [1,0,1,0,1]
  let r : Request := ⟨h,v,31,10,w,cap⟩
  let original := r.solutions .original
  let reduced := adaptive r
  let first := original.map Solution.price
  let last := reduced.map Solution.price
  let bytePrices := (blocks r .original).map JointFixed.stored
  let choices := compact r
  unless first.length == last.length && first.all last.contains &&
      choices.length == bytePrices.length &&
      bytePrices.all (choices.map JointFixed.stored).contains do
    throw <| IO.userError "prices"
  let mut changed := 0
  let mut wires := 0
  for x in original++reduced do
    let raw := JointFixed.write x
    unless inflateFixed h v.length raw == some v && x.run w cap h == some v &&
        raw.length == (JointFixed.stored x).1 do throw <| IO.userError "wire"
    wires := wires+1
  for x in reduced do
    if !original.contains x then changed := changed+1
  let useBank := decide (2*w-2 ≤ cap)
  IO.println s!"{id},{w},{cap},{useBank},{first.length},{bytePrices.length},{changed},{wires}"

end FPolicyStudy

def main : IO Unit := do
  IO.println "case,width,history,calendar,bit_points,byte_points,changed_witnesses,wire_checks"
  let data : List Bytes := [[],[0,143,144,255],Joint.Standalone.bytes,List.replicate 41 1,
    (List.range 64).map (fun i => UInt8.ofNat (i%7)),
    (List.range 57).map (fun i => UInt8.ofNat ((i+i/9)%5))]
  for (v,id) in data.zipIdx do
    for w in [2,4,7,8,12,16] do
      for c in [0,w,2*w-3,2*w-2,32768] do FPolicyStudy.test v id w c
