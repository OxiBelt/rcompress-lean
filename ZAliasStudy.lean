import RCompress.Formats.Zstd.LiteralCut

open RCompress Wire Zstd.Literals Zstd.Literals.Short
namespace ZAliasStudy

def rawChoices (k n : Nat) : List Bytes :=
  (if n < 32 then [little 1 (8*n+k)] else []) ++
  (if n < 4096 then [little 2 (16*n+4+k)] else []) ++
  [little 3 (16*n+12+k)]

def codedChoices (k n m : Nat) (f : Bool) :=
  ([(10,3),(14,4),(18,5)] : List (Nat × Nat)).filterMap fun (b,len) =>
    if n < 2^b && m < 2^b && (if f then n ≥ 6 && m ≥ 6 else len == 3) then
      let tag := if f then len-2 else 0
      some (little len (k+4*tag+16*(n+2^b*m)))
    else none

def check (h : Header) (options : List Bytes) (counts : Array Nat) : IO (Array Nat) := do
  let best := choose h
  unless options.head? == some best do throw <| IO.userError "minimum"
  let mut seen := counts
  let tail : Bytes := [128,1,91,0,0,17]
  for t in options do
    let diff := t.length-best.length
    unless readHeader (t++tail) == some (h,tail) && diff ≤ 2 do
      throw <| IO.userError "header"
    if h.packed ≤ 64 then
      let payload := List.replicate h.packed (254 : UInt8)
      unless divide (t++payload++tail) == some (h,payload,tail) &&
          (divide (t++payload).dropLast).isNone do throw <| IO.userError "split"
    seen := seen.modify diff (·+1)
  return seen

def report (name : String) (k : Nat) (counts : Array Nat) : IO Unit := do
  IO.println s!"{name},{k},{counts[0]!},{counts[1]!},{counts[2]!}"

end ZAliasStudy

def main : IO Unit := do
  IO.println "layout,kind,shortest,plus_one,plus_two"
  for k in [0,1] do
    let mut seen := #[0,0,0]
    for n in (List.range 4096)++[4096,4097,131071,131072,131073,1048575] do
      seen ← ZAliasStudy.check (raw k n) (ZAliasStudy.rawChoices k n) seen
    ZAliasStudy.report "plain" k seen
  let bounds := [0,1,2,5,6,7,10,31,32,255,256,1023,1024,1025,4095,4096,
    16383,16384,16385,131071,131072,131073,262143]
  for k in [2,3] do
    for four in [false,true] do
      let mut seen := #[0,0,0]
      for n in bounds do
        for m in bounds do
          let choices := ZAliasStudy.codedChoices k n m four
          if choices.isEmpty then continue
          seen ← ZAliasStudy.check ⟨k,n,m,four⟩ choices seen
      ZAliasStudy.report (if four then "four" else "one") k seen
