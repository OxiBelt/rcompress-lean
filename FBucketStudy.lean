import RCompress.Formats.Deflate.JointBuckets

open RCompress LZ LZ.Wave Deflate Deflate.JointFixed

namespace FBucketStudy

def test (w id : Nat) (ds : List Nat) : IO Unit := do
  let bank := Buckets.build w ds
  let good := Buckets.select w ds
  unless bank.size == farKey w+1 && good.length ≤ bank.size &&
      good == Buckets.select w ds.reverse && good == Buckets.select w (ds++ds) do
    throw <| IO.userError "order"
  for d in ds do
    let some (some e) := bank[JointFixed.index w d]? | throw <| IO.userError "uncovered"
    unless distance e ≤ distance d && min w d ≤ min w e && good.contains e do
      throw <| IO.userError "dominance"
  unless good.all ds.contains do throw <| IO.userError "origin"
  IO.println s!"{w},{id},{ds.length},{bank.size},{good.length},{good.sum}"

end FBucketStudy

def main : IO Unit := do
  IO.println "width,case,offered,slots,selected,checksum"
  let all := List.range' 1 32768
  let subsets := [[],[1],[1,5,4,3,8,6,4,5,5,32768],all,
    all.filter (fun d => d%31 == 5),all.filter (fun d => d%256 == 0)]
  for w in [1,2,3,4,5,7,8,16,24,32,64,128,256,1024,16384] do
    for (ds,id) in subsets.zipIdx do FBucketStudy.test w id ds
