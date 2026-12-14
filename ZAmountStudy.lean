import RCompress.Formats.Zstd.SectionNormalize
import RCompress.Formats.Zstd.LiteralEncode
import RCompress.Formats.Zstd.Decoder

open RCompress Zstd Zstd.Seq
namespace ZAmountStudy

/-- Direct radix-256 decoding for the independent test. -/
def oracle (numeric : Bool) : Bytes → Option (Nat × Bytes)
  | [] => none
  | x::xs => if x < 128 then some (x.toNat,xs) else
    match xs with
    | [] => none
    | y::ys =>
      if x == 255 then
        match ys with
        | [] => none
        | z::zs => some (32512+y.toNat+256*z.toNat,zs)
      else
        let v := 256*(x.toNat-128)+y.toNat
        if numeric || v != 0 then some (v,ys) else none

def inspect (xs : Bytes) : IO (Nat × Nat) := do
  let mut drops := (0,0)
  for p in [Count.Rule.firstByte,.numeric] do
    let n := oracle (p == .numeric) xs
    let ys := Count.shrink p xs
    unless Count.read p xs == n && readAmount ys == n &&
        Count.shrink p ys == ys && xs.length ≤ ys.length+1 do
      throw <| IO.userError "count"
    if let some (amount,tail) := n then
      unless ys == writeAmount amount++tail do throw <| IO.userError "minimum"
    else
      unless ys == xs do throw <| IO.userError "truncation"
    if ys != xs then
      drops := if p == .numeric then (drops.1,drops.2+1) else (drops.1+1,drops.2)
  return drops

def counts : IO Unit := do
  let mut tests := 1
  let mut old := 0
  let mut alt := 0
  let _ ← inspect []
  for x in [:256] do
    let _ ← inspect [UInt8.ofNat x]
    tests := tests+1
    for y in [:256] do
      let (a,b) ← inspect [UInt8.ofNat x,UInt8.ofNat y]
      let _ ← inspect [255,UInt8.ofNat x,UInt8.ofNat y,11,32]
      old := old+a
      alt := alt+b
      tests := tests+2
  for n in [:98048] do
    let _ ← inspect (writeAmount n++[253,127,6])
    tests := tests+1
  unless old == 127 && alt == 128 do throw <| IO.userError "aliases"
  IO.println s!"{tests} inputs, {old} first-byte and {alt} numeric shortenable two-byte prefixes"

def file (seq : Bytes) :=
  let payload := Literals.store [65]++seq
  plainHeader.bytes ++ (Block.mk true 2 payload.length payload).bytes

def pair (dir : System.FilePath) (n : Nat) : IO Unit := do
  let qs := (List.range n).map fun i => Sequence.mk (if i == 0 then 1 else 0) 4 3
  let some short := if n == 0 then some [0] else standard qs
    | throw <| IO.userError "encode"
  let long := Count.wide n++short.drop 1
  let expected := List.replicate (1+3*n) (65 : UInt8)
  unless Count.shrink .numeric long == short && short.length+1 == long.length &&
      (Count.interpret .numeric none long).isSome &&
      (readSection none long).isSome == (n != 0) &&
      decode http expected.length (file short) == some expected &&
      decode http expected.length (file long) == (if n == 0 then none else some expected) do
    throw <| IO.userError "pair"
  IO.FS.writeBinFile (dir / s!"{n}.bin") ⟨expected.toArray⟩
  IO.FS.writeBinFile (dir / s!"{n}-wide.zst") ⟨(file long).toArray⟩
  IO.FS.writeBinFile (dir / s!"{n}-short.zst") ⟨(file short).toArray⟩
  IO.println s!"{n},{expected.length},{(file short).length},{(file long).length},{n != 0}"

end ZAmountStudy

def main (args : List String) : IO Unit := do
  if args == [] then return ← ZAmountStudy.counts
  let [dir] := args | throw <| IO.userError "directory"
  IO.FS.createDirAll dir
  IO.println "count,output,short,wide,wide_default"
  for n in [0,1,2,3,4,63,126,127] do
    ZAmountStudy.pair dir n
