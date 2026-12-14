import RCompress.Experiments.MeldEdge
import RCompress.Experiments.OptionalHeaders

open RCompress Deflate Wire LZ Collect
open RCompress.Deflate.Splice.Align (routes)

namespace MeldStudy

def expected (xs : Bytes) : Inspect.Data := ⟨xs.length,CRC.digest4 xs,Adler.checksum xs⟩
def save (dir : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩
def read (f : String) : IO Bytes := do return (← IO.FS.readBinFile f).toList

def guard (k : Nat) (b : Bundle) (goal : Inspect.Data) (width : Nat) : IO Unit := do
  unless b.info == goal && b.header.info == width && b.field.length+6 == b.zlibBytes.length &&
      b.field.length+18 == b.gzipBytes.length && b.zlibBytes.take 2 == b.header.bytes &&
      (b.gzipBytes.drop 10).take b.field.length == b.field &&
      (b.zlibBytes.drop 2).take b.field.length == b.field && b.info.length == k do
    throw <| IO.userError "metadata"

def write (dir : System.FilePath) (key : String) (b : Bundle) : IO Unit := do
  save dir (key++".gz") b.gzipBytes
  save dir (key++".zz") b.zlibBytes

def trial (dir : System.FilePath) (key : String) (x bs : Bytes) : IO Unit := do
  let n := x.length
  let goal := expected x
  let some fs := Collect.file n bs | throw <| IO.userError "cursor"
  let some b := reframe 2 n bs | throw <| IO.userError "source"
  let k := fs.length-1
  let some width := (List.range 8).find? (fun i => fs.all (fun f => f.distance ≤ 2^(8+i))) |
    throw <| IO.userError "distance"
  guard n b goal width
  unless b.gzipBytes.length+18*k ≤ bs.length && b.zlibBytes.length+18*k+12 ≤ bs.length do
    throw <| IO.userError "lower bound"
  save dir (key++".bin") x
  write dir (key++"-raw") b
  let mut number := 0
  let mut matched := false
  let mut upper := 0
  let mut aligned := bs.length
  for q in routes (chunks fs) do
    let some chosen := Collect.render 2 fs q | throw <| IO.userError "render"
    guard n chosen goal width
    if chosen.field == b.field then matched := true
    let size := chosen.gzipBytes.length
    if q.score.shifts == 0 then aligned := min aligned size
    unless b.field.length+q.score.blocks ≤ q.score.bytes && q.score.bytes == chosen.field.length &&
        size+13*k ≤ bs.length do throw <| IO.userError "layout"
    upper := max upper size
    write dir (key++"-"++toString number) chosen
    number := number+1
  unless matched && aligned ≤ upper do throw <| IO.userError "front"
  IO.println s!"{key},{n},{fs.length},{bs.length},{bytes fs},{b.gzipBytes.length},{b.zlibBytes.length},{number},{aligned},{upper},{capacity fs},{b.header.window}"
  (← IO.getStdout).flush

def test (dir : System.FilePath) : IO Unit := do
  trial dir "edge" (Edge.plain++Edge.plain) Edge.input
  trial dir "minimal" [] (List.replicate 8 smallest).flatten
  let a := Experiments.OptionalHeaders.packet 31 true [1,2,3]
  trial dir "names" [1,2,3] (smallest++a++smallest)
  for d in [1,256,257,513,4097,16385,32768] do
    let span := (List.range d).map UInt8.ofNat
    let xs := (LZ.appendCopy span.toArray d 258).toList
    let tokens := span.map Token.lit ++ [.copy d 258]
    let raw := Packed.block 64 tokens
    let one := Gzip.wrap {} xs raw
    trial dir s!"dist{d}" (xs++[42]++xs) (one++Gzip.encode [42]++one)
  let bad := Gzip.wrap {} [42,42,42] (pack (fixedBlock true [.copy 1 3]))
  for xs in [[],bad,Gzip.encode [42]++bad,Edge.input.dropLast,Edge.input++[0],
      Edge.input.modify 17 (· ^^^ 1)] do
    unless (reframe 2 1000 xs).isNone do throw <| IO.userError "admission"
  unless (reframe 2 9 Edge.input).isNone do throw <| IO.userError "total"

def full (dir : System.FilePath) (paths : List String) : IO Unit := do
  let mut texts := #[]
  let mut streams := #[]
  for path in paths do
    let xs ← read path
    let a ← read (path++".1.gz")
    let b ← read (path++".6.gz")
    let c ← read (path++".9.gz")
    trial dir ((System.FilePath.mk path).fileName.getD "missing") (xs++xs++xs) (a++b++c)
    texts := texts.push xs
    streams := streams.push b
  trial dir "forward" texts.toList.flatten streams.toList.flatten
  trial dir "reverse" texts.toList.reverse.flatten streams.toList.reverse.flatten

end MeldStudy

def main (args : List String) : IO Unit := do
  let dir::paths := args | throw <| IO.userError "MeldStudy DIR [FILE...]"
  IO.FS.createDirAll dir
  IO.println "workload,output,members,input,payload,gzip,zlib,front,zero_shift,max_gzip,distance,window"
  if paths.isEmpty then MeldStudy.test dir else MeldStudy.full dir paths
