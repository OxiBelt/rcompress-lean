import RCompress.Formats.Deflate.JointSelector

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FSelectStudy

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let h : Bytes := [1,0,1,0,1,0]
  let r : Request := ⟨h,v,31,12,w,cap⟩
  let mut before := 0
  let mut after := 0
  let mut spans := 0
  let mut high := 0
  let mut mult := 0
  let f := Test.flat fixedPrice 10
  for i in [h.length:h.length+v.length] do
    let all := Joint.admitted r.work.restricted r.work.cap i
    let reduced := Sweep.edges r i
    let quick := Spans.edges distance r.work.restricted w r.work.cap i
    unless reduced.all all.contains &&
        all.all (fun t => reduced.any (fun u => f.usable w r.work.cap u t)) do
      throw <| IO.userError "replacement"
    before := before+all.length
    after := after+reduced.length
    spans := spans+quick.length
    high := max high (Sweep.top r i)
    if reduced.length > quick.length then mult := mult+1
  IO.println s!"{id},{w},{cap},{before},{after},{spans},{high},{mult}"

end FSelectStudy

def main : IO Unit := do
  IO.println "case,width,cap,edges,bank,span_filter,top,more_than_spans"
  let data : List Bytes :=
    [[],[0,1,0,1,1,1],Joint.Standalone.bytes,
     List.replicate 40 1,(List.range 56).map (fun i => UInt8.ofNat (i%3)),
     (List.range 64).map (fun i => UInt8.ofNat ((i+i/7)%4))]
  for (v,id) in data.zipIdx do
    for w in [1,3,4,7,8,12,16] do
      for cap in [2*w-2,32768] do FSelectStudy.test v id w cap
