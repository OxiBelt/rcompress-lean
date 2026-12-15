import RCompress.Formats.Deflate.JointBytes

open RCompress LZ LZ.Wave Deflate Deflate.JointFixed Joint

namespace FBytesStudy

def data : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (data n).flatMap fun v => [0::v,1::v]

def test (n w : Nat) : IO Unit := do
  let mut inputs := 0
  let mut all := 0
  let mut before := 0
  let mut kept := 0
  let mut losses := 0
  for v in data n do
    let r := Request.full [] v 8 w 32768
    let paths := LZ.enumerate limits [] v
    let prices := paths.map fun ts =>
      ((Packed.block 64 ts).length,(Direct.plan w (Shortcut.program 32768 ts)).length)
    let expected := Oracle.pareto prices
    let xs := r.solutions .span
    let ys := Project.prune JointFixed.stored xs
    let got := ys.map JointFixed.stored
    unless expected.length == got.length && expected.all got.contains && !got.isEmpty &&
        ys.all (fun x => inflate v.length (JointFixed.write x) == some v) do
      throw <| IO.userError "rounding"
    if xs.length > ys.length then losses := losses+1
    inputs := inputs+1
    all := all+paths.length
    before := before+xs.length
    kept := kept+ys.length
  IO.println s!"{n},{w},{inputs},{all},{before},{kept},{losses}"

end FBytesStudy

def main : IO Unit := do
  IO.println "length,width,inputs,paths,bit_points,byte_points,changed"
  for n in [:10] do
    for w in [2,3,4,5,7,8] do FBytesStudy.test n w
