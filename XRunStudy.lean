import RCompress.Formats.Deflate.XRunModel

open RCompress Deflate Deflate.Describe
namespace XRunStudy

def rotate (ls : List Nat) (i : Nat) := Id.run do
  let used := ls.filter (· > 0)
  let arranged := if i < 8 then used else if i < 12 then used.mergeSort (· ≤ ·)
    else (used.zipIdx.mergeSort fun a b => a.2*(i+5)%293 ≤ b.2*(i+5)%293).map Prod.fst
  let r := i % arranged.length
  let mut rest := arranged.drop r ++ arranged.take r
  let mut out := []
  for x in ls do
    if x == 0 then out := 0 :: out
    else
      out := rest.headD 0 :: out
      rest := rest.tail
  return out.reverse

def test (name : String) (b : Dynamic.Books) : IO Unit := do
  let old := Joint.input b
  let some x := Zeros.pick (batches old) | throw <| IO.userError "unavailable"
  let p := Joint.Raw x.fields
  let charge := Transpose.energy p old
  let mut fixedCost := 0
  let mut trained := 0
  let mut better := 0
  let mut raised := 0
  let mut saved := 0
  for i in [:16] do
    let input := rotate b.literals i ++ b.distances
    let some a := Dynamic.make .complete b.literals.length input
      | throw <| IO.userError "permutation"
    let some z := prepare .complete a x.fields | throw <| IO.userError "code"
    let optimum := (Zeros.bits a).length
    unless z.length+charge == x.price+Transpose.energy p input &&
        Joint.group (batches input) 0 == Joint.group (batches old) 0 &&
        optimum ≤ z.length do throw <| IO.userError "prediction"
    fixedCost := fixedCost+z.length
    trained := trained+optimum
    if optimum < z.length then better := better+1
    if z.length > x.price then raised := raised+1
    saved := max saved (z.length-optimum)
  IO.println s!"{name},{x.price},{charge},{fixedCost},{trained},{better},{raised},{saved}"
  (← IO.getStdout).flush

end XRunStudy

def main : IO Unit := do
  IO.println "book,original,positive,total_fixed,total_optimal,improved,more_than_original,peak"
  XRunStudy.test "dense" Dynamic.dense
  for n in [0,3,9,16,33,64,96,128,223,255] do
    let xs := (List.range (n+1)).flatMap fun i =>
      List.replicate ((i*7+i/5)%31+1) (LZ.Token.lit (UInt8.ofNat i))
    XRunStudy.test s!"active-{n+1}" (Training.train xs)
