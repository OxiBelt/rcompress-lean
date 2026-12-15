import RCompress.Cost.RepairLimit
import RCompress.Formats.Deflate.TrainedWriter
import RCompress.Formats.Gzip.Member

open RCompress Deflate LZ Wire

namespace DSmallStudy

def overlap (d : Nat) (n : Nat) (b : Dynamic.Books) (h : Bytes) : IO Bool := do
  let ts := List.replicate n (Token.copy d 258)
  let goal := (List.range (258*n)).map fun i => (h[i%d]?).getD 0
  let fee := Variant.Learn.wire b true ts
  let edited := Last.patch ts goal
  let strict := body b.ll b.dd edited
  let suffix := low 11 44
  let replay := readBody b.ll b.dd (edited.length+1) (strict++suffix)
  let active := (Last.added ts goal).all fun x => 0 < PrefixCode.width b.literals x.toNat
  let ok := replay == some (edited,suffix)
  unless Variant.expand b.ll b.dd 32768 h goal.length (fee++suffix) == some (goal,suffix) &&
      active == ok && strict.length == fee.length + Last.charge b (Last.added ts goal) &&
      (Last.added ts goal).length == n do throw <| IO.userError "split"
  if ok then
    unless Variant.expand b.ll b.dd 32768 h goal.length (strict++suffix) == some (goal,suffix) do
      throw <| IO.userError "patch"
  return ok

def trial (dir : System.FilePath) (k : Nat) : IO Unit := do
  let ts := Surplus.symbols k false
  let output := Surplus.digitBlock k ++ List.replicate (257*k+258) (13 : UInt8)
  let b := Surplus.books true
  let head := Variant.Dual.code b
  let repaired := Last.patch ts output
  let raw := (Training.append 64 {} b (true::false::true::head) repaired).finish
  let file := Gzip.wrap {} output raw
  let charge := Last.charge b (Last.added ts output)
  let alternateBytes := (head.length+Surplus.bodyBits k true+10)/8
  let expected := (head.length+Surplus.bodyBits k true+charge+10)/8
  unless charge == 14 && raw.length == expected && expected ≤ alternateBytes+2 &&
      Gzip.decode output.length file == some output do throw <| IO.userError "strict"
  IO.FS.writeBinFile (dir / s!"{k}.gz") ⟨file.toArray⟩
  IO.FS.writeBinFile (dir / s!"{k}.bin") ⟨output.toArray⟩
  IO.println s!"{k},{output.length},{ts.length},{repaired.length},{charge},{alternateBytes},{expected}"
  (← IO.getStdout).flush

end DSmallStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dsmall"
  IO.FS.createDirAll dir
  let mut count := 0
  let mut blocked := 0
  for x in [:256] do
    let ok ← DSmallStudy.overlap 1 1 (Surplus.books true) [UInt8.ofNat x]
    unless ok == (x < 14) do throw <| IO.userError "eligibility"
    if !ok then blocked := blocked+1
  for d in [1,2,3,4,7,15,16,127,257,258,259,1024,32768] do
    let h := (List.range d).map UInt8.ofNat
    for n in [1,2,4,8] do
      unless ← DSmallStudy.overlap d n Dynamic.dense h do throw <| IO.userError "dense"
      count := count+1
  IO.println s!"dense,{count},blocked,{blocked}"
  IO.println "k,bytes,original,patched,extra_bits,compatible,strict"
  for k in [1,2,3,5,8,12,16] do DSmallStudy.trial dir k
