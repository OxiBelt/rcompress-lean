import RCompress.Formats.Deflate.InspectMany
import RCompress.Formats.Zlib.ZlibCopy
import RCompress.Experiments.OptionalHeaders
open RCompress Deflate Inspect

namespace InspectStudy

def reference (xs : Bytes) : Data := ⟨xs.length,CRC.digest4 xs,Adler.checksum xs⟩

def one (xs body : Bytes) (flags : Nat) : IO Unit := do
  let head := Experiments.OptionalHeaders.metadata flags false
  let gz := Gzip.wrap head xs body
  let zz := Zlib.wrap none 1 xs body
  let suffix : Bytes := [0xa3,0x65,0x42]
  let n := xs.length
  let goal := reference xs
  for w in [0,1,8,255] do
    unless payload .complete w 32768 [] n (body++suffix) == some (goal,body,suffix) &&
        member w n (gz++suffix) == some (⟨head,goal,body⟩,suffix) &&
        zlib none w n (zz++suffix) == some (⟨Zlib.Header.make 1 false,goal,body⟩,suffix) do
      throw <| IO.userError s!"suffix or width {w}"
    unless gzip w n gz == some goal && gzip w n (gz++suffix) == none &&
        strict ((zlib none w n zz).map shown) == some goal do throw <| IO.userError "whole"
    if n > 0 then
      unless (member w (n-1) gz).isNone && (zlib none w (n-1) zz).isNone do
        throw <| IO.userError "quota"
  for j in [1:9] do
    let bad := gz.modify (gz.length-j) (· ^^^ 1)
    unless gzip 8 n bad == none && gzip 8 (n*2) (gz++bad) == none do
      throw <| IO.userError "gzip trailer"
  for j in [1:5] do
    let bad := zz.modify (zz.length-j) (· ^^^ 1)
    unless (zlib none 8 n bad).isNone do throw <| IO.userError "zlib trailer"

def oracle : IO Unit := do
  let mut count := 0
  for i in [:32] do
    let xs := (List.range (3*i)).map fun j => UInt8.ofNat (j*77+i)
    let ts := xs.map LZ.Token.lit
    for body in [store xs,Wire.pack (fixedBlock true ts),Wire.pack (denseBlock true ts)] do
      one xs body i
      count := count+1
  let word := Wire.pack (fixedBlock true [])
  for pad in [:64] do
    let bytes := word.modify 1 (fun x => x ||| UInt8.ofNat (pad*4))
    unless payload .complete 4 32768 [] 0 bytes == some (reference [],bytes,[]) do
      throw <| IO.userError "padding"
  let mut chain := []
  let mut source := []
  for i in [:17] do
    let xs := List.replicate (i*13) (UInt8.ofNat i)
    chain := chain ++ Gzip.encode xs
    source := source ++ xs
  unless gzip 8 source.length chain == some (reference source) &&
      gzip 8 (source.length-1) chain == none && gzip 8 1 [] == none do
    throw <| IO.userError "series"
  for (d,n) in [(1,3),(2,258),(15,245),(256,256),(32768,258)] do
    let h := (List.range (d+2)).map fun i => UInt8.ofNat (i*i+7)
    let some word := Zlib.Symbolic.encode true h d n | throw <| IO.userError "preset"
    let some message := Zlib.decode (some h) n word | throw <| IO.userError "reference"
    unless strict ((zlib (some h) 8 n word).map shown) == some (reference message) &&
        (zlib none 8 n word).isNone do throw <| IO.userError "dictionary"
  IO.println s!"{count} block/header combinations, 64 paddings, 17 members, 5 presets"

def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

def report (path : String) : IO Unit := do
  let xs ← load path
  let name := (System.FilePath.mk path).fileName.getD path
  let n := xs.length
  let expected := reference xs
  for level in [1,6,9] do
    let a ← load s!"{path}.{level}.raw"
    let b ← load s!"{path}.{level}.gz"
    let c ← load s!"{path}.{level}.zz"
    unless strict (raw .complete 8 32768 [] n a) == some expected &&
        gzip 8 n b == some expected && strict ((zlib none 8 n c).map shown) == some expected do
      throw <| IO.userError s!"wire {name} {level}"
    IO.println s!"{name},{level},{n},{a.length},{b.length},{c.length},{expected.crc},{expected.adler}"
    (← IO.getStdout).flush

def archive (dir : String) : IO Unit := do
  let raw ← load (dir++"/corpus/all.can")
  let chain ← load (dir++"/corpus/chain.gz")
  unless gzip 8 raw.length chain == some (reference raw) do throw <| IO.userError "members"
  let message ← load (dir++"/flags/message.bin")
  let preset ← load (dir++"/flags/preset.bin")
  let mut valid := 0
  for file in ← (System.FilePath.mk (dir++"/flags")).readDir do
    if file.fileName.endsWith ".zz" then
      let b ← load file.path.toString
      unless strict ((zlib (some preset) 8 message.length b).map shown) == some (reference message) do
        throw <| IO.userError "flag"
      valid := valid+1
  let long ← load (dir++"/optional/packed.members")
  let source ← load (dir++"/optional/answer")
  unless gzip 8 source.length long == some (reference source) do throw <| IO.userError "options"
  IO.println s!"{valid} flag settings, {raw.length} corpus bytes, {source.length} optional-header bytes"

end InspectStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => InspectStudy.oracle
  | ["--archive",dir] => InspectStudy.archive dir
  | [] => throw <| IO.userError "InspectStudy --oracle | --archive CACHE | FILE..."
  | paths =>
    IO.println "input,level,n,raw,gzip,zlib,crc32,adler32"
    for f in paths do InspectStudy.report f
