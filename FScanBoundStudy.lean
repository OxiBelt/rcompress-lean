import RCompress.Formats.Deflate.JointScanBound

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FScanBoundStudy

def test (v : Bytes) (id w depth : Nat) : IO Unit := do
  let r : Request := ⟨[],v,31,depth,w,32768⟩
  let mut slots := 0
  let mut inserts := 0
  let mut observed := 0
  let mut bound := 0
  let mut candidates := 0
  let mut tests := 0
  for i in [:v.length] do
    let top := Sweep.top r i
    let spans := Sweep.spans r i
    let q := Calendar.build top spans
    let visits := Calendar.updates q top (top-2)
    let high := (top-2)*(farKey w+1)
    let output := (Sweep.edges r i).length
    unless visits == spans.length && output ≤ 1+high && top ≤ 258 do
      throw <| IO.userError "counts"
    slots := slots+q.size
    inserts := inserts+visits
    observed := observed+output-1
    bound := bound+high
    candidates := candidates+(spans.flatMap Span.tokens).length
    tests := tests+(Spans.order distance w r.work.cap).cost spans
  IO.println s!"{id},{w},{depth},{slots},{inserts},{observed},{bound},{candidates},{tests}"

end FScanBoundStudy

def main : IO Unit := do
  IO.println "case,width,depth,buckets,updates,copies,price_slots,raw_copies,span_tests"
  let data : List Bytes := [List.replicate 64 9,(List.range 80).map (fun i => UInt8.ofNat (i%4)),
    (List.range 96).map (fun i => UInt8.ofNat ((i+i/11)%3)),
    (List.range 96).map (fun i => UInt8.ofNat ((i*i+i/3)%127))]
  for (v,id) in data.zipIdx do
    for w in [4,8,16,32] do
      for depth in [1,4,12] do FScanBoundStudy.test v id w depth
