import RCompress.Algorithms.Waves.TransferWitness

open RCompress LZ LZ.Wave Direct Shape

namespace PBadStudy

def test (w cap : Nat) : IO Unit := do
  let h := List.replicate cap (0 : UInt8)
  let p : Limits := ⟨32768,3,258⟩
  let mut rejected := 0
  let mut prefixLength := 0
  let mut suffixLength := 0
  let mut worst := 0
  let mut examined := 0
  for d in [1:cap+1] do
    for e in [1:cap+1] do
      for n in [3,4,5,7,8,13,24,32] do
        examined := examined+1
        if Shape.check w cap n d e then continue
        let (i,j) := ends w cap n d e
        let o := if decide (Better (act w cap n d i) (act w cap n e i)) then j else i
        let x := act w cap n d o
        let y := act w cap n e o
        let k := if x.issued > y.issued then 0 else w-y.used
        let a := sample o n d k
        let b := sample o n e k
        let expected := List.replicate (o+n+k) (0 : UInt8)
        let left := Shortcut.program cap a
        let right := Shortcut.program cap b
        unless LZ.decode p h a == some expected && LZ.decode p h b == some expected &&
            (Direct.plan w left).length > (Direct.plan w right).length &&
            o ≤ w && k ≤ w do throw <| IO.userError "obstruction"
        rejected := rejected+1
        prefixLength := prefixLength+o
        suffixLength := suffixLength+k
        worst := max worst (o+k)
  IO.println s!"{w},{cap},{examined},{rejected},{prefixLength},{suffixLength},{worst}"

end PBadStudy

def main : IO Unit := do
  IO.println "width,cap,substitutions,rejections,prefix_bytes,suffix_bytes,largest_context"
  for w in [2,3,4,5,6,7,8,12,16] do
    for cap in [w,2*w] do PBadStudy.test w cap
