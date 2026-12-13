import RCompress.Formats.Zstd.Dict.DictInsert
import RCompress.Pipeline.ZstdReportPull
open RCompress Wire Zstd Zstd.Dict

namespace EchoStudy

def content (n : Nat) := (List.range n).map fun i => UInt8.ofNat (i*31+11)
def period (data : Bytes) (d n : Nat) :=
  let a := (data.drop (data.length-d)).toArray
  (List.range n).map fun i => a[i%d]!

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "case,id,bytes,distance,match,insert,checksum,dictionary,frame"
  let save (label : String) (id bytes d n count : Nat) (on : Bool)
      (produced : Option (Bytes × Bytes)) (output : Bytes) := do
    let some (dict,wire) := produced | throw <| IO.userError s!"unavailable {label}"
    unless wire.length ≤ (if count == 0 then 21+4*on.toNat else 256) &&
        output.length == count+n do throw <| IO.userError "length"
    for rule in [WindowRule.rfc,.inclusive] do
      let some d := readDictionary rule dict | throw <| IO.userError "dictionary"
      let p := policy d rule
      let k := output.length
      unless (Report.file p k (wire.map fun byte => [byte])).toOption == some output do
        throw <| IO.userError s!"packets {label}"
      unless Zstd.decode p k wire == some output && Zstd.decode p (k-1) wire == none &&
          Zstd.decode p k wire.dropLast == none && Zstd.decode http k wire == none do
        throw <| IO.userError s!"whole {label}"
      if on then
        unless Zstd.decode p k (wire.modify (wire.length-1) (· ^^^ 1)) == none do
          throw <| IO.userError "changed checksum"
    IO.FS.writeBinFile (dir / (label++".dict")) ⟨dict.toArray⟩
    IO.FS.writeBinFile (dir / (label++".zst")) ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / (label++".bin")) ⟨output.toArray⟩
    IO.println s!"{label},{id},{bytes},{d},{n},{count},{on},{dict.length},{wire.length}"
    (← IO.getStdout).flush
  for (id,bytes,d,n) in [(1,8,1,3),(255,9,9,10),(256,16,16,17),(43013,256,17,131072),
      (65535,2048,2048,4097),(65536,257,257,257),(4294967295,8,8,258),
      (43013,131073,131073,64)] do
    let data := content bytes
    for hash in [false,true] do
      save s!"copy-{id}-{bytes}-{hash}" id bytes d n 0 hash (Echo.build id d n data hash)
        (period data d n)
  let data := content 256
  for (label,mode,count) in [("raw",Use.store,1),("one",Use.reuse false,3),
      ("four",Use.reuse true,6),("four-long",Use.reuse true,93)] do
    let xs := content count
    for hash in [false,true] do
      save s!"{label}-{hash}" 43013 256 128 1024 count hash (Insert.build 43013 128 1024 data xs mode hash)
        (xs++period (data++xs) 128 1024)
  for b in [0,1] do
    let xs := List.replicate 8 (UInt8.ofNat b)
    save s!"content-{b}" 43013 8 1 8 0 false (Echo.build 43013 1 8 xs false) xs

def oracle : IO Unit := do
  let mut bins := Array.replicate 3 0
  for n in [3:131073] do
    let some wire := Echo.command 43013 n | throw <| IO.userError "no frame"
    let some (.standard h [b] none) := (readFrame wire).map Prod.fst
      | throw <| IO.userError "one block"
    let id := h.dictionary
    let some ([],_,rest) := Literals.read none 0 b.payload | throw <| IO.userError "literal pool"
    let some ([q],_) := Seq.readSection (some Seq.defaults) rest | throw <| IO.userError "sequence"
    unless id == 43013 && q.literals == 0 && q.offset == 1 && q.length == n &&
        wire.length == Echo.overhead id n false && 17 ≤ wire.length && wire.length ≤ 19 do
      throw <| IO.userError "symbolic quote"
    bins := bins.modify (wire.length-17) (·+1)
  for b in [:256] do
    let value := UInt8.ofNat b
    let data := List.replicate 8 value
    let some wire := Echo.command 43013 8 | throw <| IO.userError "missing token"
    let dict := (Echo.context 43013 1 data).emit compact
    unless recover .rfc 8 dict [wire] == some data do throw <| IO.userError "key"
  for (d,n,size) in [(0,3,8),(9,3,8),(8,131073,8),(8,2,8),(1,3,7)] do
    unless (Echo.build 43013 d n (content size) false).isNone do throw <| IO.userError "invalid"
  IO.println s!"131070 match lengths, {bins} frame bins, 256 contents under one ID"

end EchoStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => EchoStudy.vectors dir
  | ["--oracle"] => EchoStudy.oracle
  | _ => throw <| IO.userError "EchoStudy --vectors DIR | --oracle"
