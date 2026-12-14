import RCompress.Experiments.CloseEdge
import RCompress.Cost.EarnObserve
import RCompress.Experiments.OptionalHeaders

open RCompress Wire Deflate Collect Splice
open RCompress.Deflate.Allocate (convert assemble offers mandatory)

namespace CloseStudy

def message (p v : Nat) :=
  let x := List.replicate ((p+6)%8) (255 : UInt8)
  let raw := pack (fixedBlock true (x.map LZ.Token.lit) ++ low (padding p) v)
  (x,Gzip.wrap {} x raw)

def only : Bytes := (pack (fixedBlock true [])).modify 1 (· ||| 252)
def lastMember := Gzip.wrap {} [] only

def bytes (f : String) : IO Bytes := do return (← IO.FS.readBinFile f).toList
def save (dir : System.FilePath) (name : String) (bs : Bytes) :=
  IO.FS.writeBinFile (dir / name) ⟨bs.toArray⟩

def evidence (dir : System.FilePath) (key : String) (msg source : Bytes)
    (caps : List Nat) : IO Unit := do
  let some fs := Collect.file msg.length source | throw <| IO.userError "source"
  let some terminal := fs.getLast? | throw <| IO.userError "terminal"
  let digest := Inspect.data msg
  let count := fs.length-1
  save dir (key++".bin") msg
  for cap in caps do
    let ts := offers cap fs.dropLast
    let all := Allocate.curve ts
    let needed := mandatory ts
    if needed > 0 && (assemble 1 cap (needed-1) fs).isSome then
      throw <| IO.userError "minimum"
    for (i,n) in all do
      let some r := assemble 1 cap i fs | throw <| IO.userError key
      let wire := r.bundle
      let tail := r.finalField
      let read := Allocate.edits r.pieces
      let changed := (r.pieces.map fun s =>
        (Patch.indexed s.src (s.edit.apply s.src.toList).toArray).length).sum
      unless wire.info == digest && wire.field.length == n+tail.length &&
          wire.field.drop n == terminal.raw && terminal.raw == tail &&
          read == i && changed == i &&
          wire.gzipBytes.length+7*count ≤ source.length &&
          wire.zlibBytes.length+12 == wire.gzipBytes.length do
        throw <| IO.userError "price"
      if all.getLast? == some (i,n) && wire.gzipBytes.length+13*count > source.length then
        throw <| IO.userError "last"
      let name := key++s!"-{cap}_{i}"
      save dir (name++".gz") wire.gzipBytes
      save dir (name++".zz") wire.zlibBytes
      let literals := (r.pieces.map fun s => s.edit.tail.length+1).sum
      IO.println s!"{key},{source.length},{fs.length},{cap},{i},{literals},{wire.field.length},{wire.gzipBytes.length},{wire.zlibBytes.length},{wire.header.window}"
    (← IO.getStdout).flush

def fixtures (dir : System.FilePath) : IO Unit := do
  evidence dir "edge" Allocate.Edge.msg Allocate.Edge.input [1,2,3]
  evidence dir "single" [] lastMember [1]
  let mut x := #[]
  let mut stream := #[]
  for i in List.finRange 8 do
    let (p,v) := EditBudget.source i
    let (m,b) := message p v
    x := x.push m
    stream := stream.push b
  evidence dir "each" x.toList.flatten (stream.toList.flatten++lastMember) [1,2,3]
  let group := (List.range 8).flatMap fun p => (Pad.patterns p).map fun h => message p (value h)
  evidence dir "padding" (group.flatMap Prod.fst) (group.flatMap Prod.snd++lastMember) [3]

def run (dir : System.FilePath) (paths : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "name,input,members,cap,changes,literals,raw,gzip,zlib,window"
  if paths.isEmpty then return ← fixtures dir
  let mut texts := #[]
  let mut inputs := #[]
  for f in paths do
    let x ← bytes f
    let a ← bytes (f++".1.gz")
    let b ← bytes (f++".6.gz")
    let c ← bytes (f++".9.gz")
    evidence dir ((System.FilePath.mk f).fileName.getD "missing") (x++x++x) (a++b++c) [3]
    texts := texts.push x
    inputs := inputs.push b
  evidence dir "forward" texts.toList.flatten inputs.toList.flatten [1,2,3]
  evidence dir "reverse" texts.toList.reverse.flatten inputs.toList.reverse.flatten [1,2,3]

def oracle : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  for k in [:32] do
    let first := Experiments.OptionalHeaders.packet k false [42]
    let bs := first++lastMember
    for cap in [:4] do
      for budget in [:4] do
        match convert 2 1 cap budget bs with
        | none =>
          unless cap == 0 || budget == 0 do throw <| IO.userError "reject"
          rejected := rejected+1
        | some r =>
          unless cap > 0 && budget > 0 && r.finalField == only &&
              Gzip.decode 1 r.bundle.gzipBytes == some [42] &&
              Zlib.decode none 1 r.bundle.zlibBytes == some [42] do throw <| IO.userError "accept"
          accepted := accepted+1
    for bad in [bs.dropLast,bs++[0],bs.modify (bs.length-8) (· ^^^ 1)] do
      unless (convert 2 1 3 3 bad).isNone do throw <| IO.userError "corruption"
      rejected := rejected+1
    unless (convert 2 0 3 3 bs).isNone do throw <| IO.userError "charge"
    rejected := rejected+1
  IO.println s!"{accepted} complete conversions, {rejected} rejected calls"

end CloseStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => CloseStudy.oracle
  | dir::paths => CloseStudy.run dir paths
  | _ => throw <| IO.userError "CloseStudy --oracle | DIR [FILE...]"
