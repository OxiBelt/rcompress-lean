import RCompress.Formats.Deflate.JointLengths

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FLengthStudy

def test (w cap : Nat) : IO Unit := do
  let mut raw := 0
  let mut kept := 0
  let mut peak := 0
  let mut duplicates := 0
  let mut tested := 0
  for d in [7,16,32,64] do
    let r := Request.full (List.replicate d 3) (List.replicate 24 3) 31 w cap
    let candidates := admitted r.work.restricted cap d
    let all := r.exact.edges d
    for n in [3:25] do
      let a := (all.filter (byLength n))
      let b := perLength r d n
      unless a == b && b.length ≤ min w cap do throw <| IO.userError "partition"
      if (a.map rank).eraseDups.length < a.length then
        if cap ≥ 2*w-2 then throw <| IO.userError "saturation"
        duplicates := duplicates+1
      raw := raw+(candidates.filter (byLength n)).length
      kept := kept+a.length
      peak := max peak a.length
      tested := tested+1
  IO.println s!"{w},{cap},{tested},{raw},{kept},{peak},{duplicates}"

end FLengthStudy

def main : IO Unit := do
  IO.println "width,cap,length_classes,admitted,kept,peak,repeated_price"
  for w in [3,4,5,6,7,8,10,12,16,24,32] do
    for c in [w,2*w-2,64] do FLengthStudy.test w c
