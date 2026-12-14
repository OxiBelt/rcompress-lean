import RCompress.StudyBase
open RCompress Zstd

namespace Example

def source : Bytes := [65,66,67] ++ List.replicate 131072 7

def header (sized : Bool) (value : Nat) : RawHeader :=
  ⟨{plainHeader.desc with checksum := true,content := if sized then 2 else 0},56,0,value⟩

def frame (h : RawHeader) (x : Nat) : Bytes :=
  h.bytes ++ (Block.mk false 0 3 [65,66,67]).bytes ++ (Block.mk true 1 131072 [7]).bytes ++ Wire.little 4 x

def sample (mode : String) : Bytes :=
  let check := XXH.checksum source
  let correct := frame (header false 0) check
  match mode with
  | "source" => source
  | "first" => [65,66,67]
  | "good" => correct
  | "known" => frame (header true source.length) check
  | "length" => frame (header true (source.length+1)) check
  | "checksum" => frame (header false 0) (check+1)
  | "truncated" => correct.dropLast
  | "trailing" => correct ++ [0,1,2,3]
  | "incomplete" => correct.take 15
  | "skip" => Wire.little 4 0x184d2a5f ++ Wire.little 4 10000 ++ List.replicate 10000 99
  | _ => []

end Example

open Zstd.Incremental

def study (name mode : String) (chunk : Nat) (wire expected : Bytes) : IO Unit := do
  let mut state := Zstd.Incremental.initial expected.length
  let mut input := wire
  let mut rest := expected
  let mut pieces := 0
  let mut releases := 0
  let mut first := 0
  let mut largest := 0
  let mut peak := 0
  let mut window := 0
  let mut n := 0
  let mut charged := 0
  while !input.isEmpty do
    let (slice,more) := input.splitAt chunk
    input := more
    pieces := pieces+1
    let mut left := slice
    while !left.isEmpty do
      let some (c,ys,r) := pull http state left | throw <| IO.userError "invalid Zstandard stream"
      let len := ys.length
      n := n + (left.length-r.length)
      unless r.length < left.length && len ≤ 131072 && heldBytes c ≤ 131071 &&
          (owner state).left == (owner c).left+len do
        throw <| IO.userError "incremental bound"
      if !ys.isEmpty then
        if first == 0 then first := n
        releases := releases+1
        largest := max largest len
      peak := max peak (heldBytes c)
      if let .payload ss := (owner c).mode then
        window := max window ss.ring.cells.size
        unless ss.ring.cells.size ≤ min httpMax ss.position && ss.digest.tail.length ≤ 31 do
          throw <| IO.userError "retained data"
      unless ys == rest.take len do throw <| IO.userError "different output"
      charged := charged+len
      rest := rest.drop len
      state := c
      left := r
  unless rest.isEmpty && (machine http).atEnd state && n == wire.length && charged == expected.length do
    throw <| IO.userError "expected end of frames"
  IO.println s!"{name},{mode},{chunk},{n},{charged},{pieces},{releases},{first},{largest},{peak},{window}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if let ["--vector",name] := args then
    let data := Example.sample name
    if data.isEmpty then throw <| IO.userError "unknown vector"
    return ← (← IO.getStdout).write ⟨data.toArray⟩
  if let ["--max",size] := args then
    let some n := size.toNat? | throw <| IO.userError "expected compressed length"
    if n < 8 then throw <| IO.userError "no stream shorter than eight bytes"
    let data := Expansion.witness n
    unless data.length == n do throw <| IO.userError "length mismatch"
    return ← (← IO.getStdout).write ⟨data.toArray⟩
  IO.println "input,mode,packet,compressed,output,packets,releases,first_at,largest,peak_pending,peak_ring"
  if args.isEmpty then
    for name in ["good","known","skip"] do
      for n in [1,17,4096] do
        study name "fixture" n (Example.sample name) (if name == "skip" then [] else Example.source)
  for path in args do
    let expected := (← IO.FS.readBinFile path).toList
    let name := (System.FilePath.mk path).fileName.getD path
    for mode in ["1","19","group-priced-4096-16"] do
      let wire := (← IO.FS.readBinFile (path++"."++mode++".zst")).toList
      for n in [1,113,4096] do study name mode n wire expected
