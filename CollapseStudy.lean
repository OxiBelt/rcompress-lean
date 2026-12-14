import RCompress.StudyBase
open RCompress Wire Brotli Brotli.Run.Collapse

namespace Test

def lead (skip sym field : Nat) :=
  low 2 skip ++ (clOrder.drop skip).flatMap (fun i => putSmall (if i = sym then field else 0))

def verdict (limit : Nat) (bits : Bits) : IO (Option (Nat × Bits)) := do
  match (baseline limit).run bits, (optimized limit).run bits with
  | none,none => return none
  | some (a,r),some (b,q) =>
    unless r == q do throw <| IO.userError "different tails"
    for i in [:limit+1] do
      let x := a.word i
      unless x == b.word i do throw <| IO.userError "different words"
      if !x.isEmpty then
        let sample := x ++ [false,true]
        unless a.symbol.run sample == b.symbol.run sample do
          throw <| IO.userError "different symbol consumption"
    return some ((a.word 0).length,r)
  | _,_ => throw <| IO.userError s!"different acceptance {limit} {bits}"

def check : IO Unit := do
  let mut pairs := 0
  let mut passed := 0
  let mut cuts := 0
  let mut patterns := 0
  for s in [:18] do
    let w := if s == 16 then 8 else s
    let count := 2^w
    for skip in [0,2,3] do
      if clOrder.idxOf s < skip then continue
      for d in [1:6] do
        let header := lead skip s d ++ payload s
        let tail := [true,false,true,false,false]
        for limit in [0,26,64,255,256,258,704,1023,1024,1128] do
          let candidate ← verdict limit (header ++ tail)
          let want := 0 < s && s ≤ 16 && count ≤ limit
          unless candidate == (if want then some (w,tail) else none) do
            throw <| IO.userError s!"shape {skip} {s} {d} {limit}"
          pairs := pairs+1
          if want then passed := passed+1
        for cut in [:header.length] do
          unless (← verdict 1128 (header.take cut)).isNone do
            throw <| IO.userError "truncation accepted"
          cuts := cuts+1
      if s == 16 then
        for n in [:9] do
          for x in [:2^n] do
            let data := low n x
            unless (← verdict 256 (lead skip s 3 ++ data)).isSome == (data == tagBits) do
              throw <| IO.userError "unexpected tag payload"
            patterns := patterns+1
  IO.println s!"{pairs} singleton cases, {passed} accepted, {cuts} cuts, {patterns} tag payloads"

def vector (s field : Nat) : Bytes × Bytes :=
  let w := if s = 16 then 8 else s
  let n := 2^w
  let cmd := Uniform.fillCommand n
  let plain := List.range n
  let raw := false :: (Uniform.finalHeader n ++ Uniform.controls false ++
    lead (Run.Aux.bypass s) s field ++ payload s ++
    Uniform.leaf 704 (tagOf cmd) ++ Uniform.leaf 64 0 ++ tailOf cmd ++
    plain.flatMap (high w))
  (plain.map UInt8.ofNat,pack raw)

def generate (root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll root
  let some standardData := Brotli.standard | throw <| IO.userError "dictionary"
  for s in [1,2,3,4,5,6,7,8,16] do
    for d in [1:6] do
      let (plain,wire) := vector s d
      unless decompress standardData plain.length wire == some plain do
        throw <| IO.userError "literal vector"
      IO.FS.writeBinFile (root / s!"s{s}-{d}.bin") ⟨plain.toArray⟩
      IO.FS.writeBinFile (root / s!"s{s}-{d}.br") ⟨wire.toArray⟩

end Test

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Test.check
  | ["--vectors",dir] => Test.generate dir
  | _ => throw <| IO.userError "CollapseStudy --oracle | --vectors DIRECTORY"
