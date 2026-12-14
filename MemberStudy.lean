import RCompress.Cost.MemberCost
import RCompress.Experiments.OptionalHeaders
import RCompress.Formats.Deflate.InspectMany

open RCompress Wire Deflate Collect

namespace MemberStudy

def summary (xs : Bytes) : Inspect.Data := ⟨xs.length,CRC.digest4 xs,Adler.checksum xs⟩

def verify (k : Nat) (bs : Bytes) (expected : List (Bytes × Bytes)) : IO Unit := do
  let some fs := file k bs | throw <| IO.userError "cursor"
  let some (slow,traffic) := baseline k bs | throw <| IO.userError "oracle"
  unless fs == slow && fs.length == expected.length && bs.length ≤ traffic &&
      Gzip.decode k bs == some (expected.flatMap Prod.fst) do throw <| IO.userError "meaning"
  for (f,z) in fs.zip expected do
    unless f.info == summary z.1 && f.raw == z.2 &&
        Splice.price f.segments == f.raw.length do throw <| IO.userError "data"

def rejected (k : Nat) (bs : Bytes) : IO Unit := do
  unless (file k bs).isNone && (baseline k bs).isNone && (Gzip.decode k bs).isNone do
    throw <| IO.userError "accepted"

def oracle : IO Unit := do
  let mut checks := 0
  let mut bad := 0
  let right := (pack (fixedBlock true [])).modify 1 (· ||| 252)
  let suffix := Gzip.wrap {} [] right
  let before := store [43]
  let start := Gzip.wrap {} [43] before
  for i in [:32] do
    let msg := (List.range (i+1)).map fun j => UInt8.ofNat (j*17+i)
    let head := Experiments.OptionalHeaders.metadata i false
    let ts := msg.map LZ.Token.lit
    let k := msg.length+1
    for raw in [store msg,pack (fixedBlock true ts),pack (denseBlock true ts)] do
      let member := Gzip.wrap head msg raw
      let bs := start++member++suffix
      verify k bs [([43],before),(msg,raw),([],right)]
      checks := checks+1
      rejected (k-1) bs
      bad := bad+1
      for broken in [member.dropLast,member++[0],member.modify 3 (· ||| 32),
          member.modify (member.length-8) (· ^^^ 1),member.modify (member.length-4) (· ^^^ 1)] do
        rejected k (start++broken++suffix)
        bad := bad+1
  let copies := pack (fixedBlock true [.copy 1 3])
  rejected 4 (start++Gzip.wrap {} [43,43,43] copies)
  rejected 0 []
  IO.println s!"{checks} exact triples, {bad+2} rejections"

def cost (key : String) (k : Nat) (chunks : List Bytes) : IO (List Entry) := do
  let bs := chunks.flatten
  let some fs := file k bs | throw <| IO.userError "new"
  let some (old,actual) := baseline k bs | throw <| IO.userError "old"
  let (total,expect) := chunks.foldr (fun raw acc =>
    (raw.length+acc.1,raw.length+acc.1+acc.2)) (0,0)
  let size := (fs.map fun f => f.info.length).sum
  unless fs == old && size == k && total == bs.length && expect == actual do
    throw <| IO.userError "traffic"
  IO.println s!"{key},{k},{fs.length},{bytes fs},{bs.length},{actual},{actual-bs.length}"
  (← IO.getStdout).flush
  return fs

def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

def reports (paths : List String) : IO Unit := do
  IO.println "case,message,members,payload,shared,restart,avoided"
  if paths.isEmpty then
    for k in [1,2,3,4,8,16,32,64,128,256] do
      let _ ← cost s!"empty-{k}" 0 (List.replicate k smallest)
    let a := Experiments.OptionalHeaders.packet 31 true [1,2,3]
    let _ ← cost "long-start" 3 (a::List.replicate 32 smallest)
    let _ ← cost "long-end" 3 (List.replicate 32 smallest ++ [a])
    return
  let mut all := #[]
  let mut total := 0
  for path in paths do
    let x ← load path
    let a ← load (path++".1.gz")
    let b ← load (path++".6.gz")
    let c ← load (path++".9.gz")
    let fs ← cost ((System.FilePath.mk path).fileName.getD "missing") (3*x.length) [a,b,c]
    let digest := summary x
    for (f,k) in fs.zip [1,6,9] do
      unless f.info == digest && f.raw == (← load s!"{path}.{k}.raw") do
        throw <| IO.userError "external vector"
    total := total+x.length
    all := all.push b
  let _ ← cost "forward" total all.toList
  let _ ← cost "reverse" total all.toList.reverse

end MemberStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then MemberStudy.oracle else MemberStudy.reports args
