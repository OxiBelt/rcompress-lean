import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors

open RCompress Zstd Huffman Templates Templates.Schedule

namespace KQWireStudy

def save (root : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨xs.toArray⟩

def check (root : System.FilePath) (name : String) (xs raw : Bytes) : IO Unit := do
  for rule in [WindowRule.rfc,.inclusive] do
    let p := Group.profile rule
    unless readSeriesFast p xs.length raw == some xs && Zstd.decode p xs.length raw == some xs &&
        (xs.isEmpty || (readSeriesFast p (xs.length-1) raw).isNone) do
      throw <| IO.userError s!"profile {name}"
  save root (name++".bin") xs
  save root (name++".zst") raw
  IO.println s!"{name},{xs.length},{raw.length},131072"

end KQWireStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-paths"
  IO.FS.createDirAll root
  IO.println "case,plain,frame,window"
  for a in List.finRange 241 do
    let x := spike a
    let chunks := [x,[0,255],List.replicate 31 35,x]
    let wire := frame chunks
    unless log chunks == [⟨3,a⟩,⟨0,a⟩] && wire.length+charge none a == 6+baseline (jobs chunks) do
      throw <| IO.userError s!"retain {a.val}"
    KQWireStudy.check root s!"carry-{a.val}" chunks.flatten wire
  for n in [0,1,2,7,38,39,1023,1024,1025,16383,16384,16385] do
    let xs := (List.range n).map fun j => UInt8.ofNat (220+(j*7+j/3)%16)
    let cut := if n < 1024 then 38 else n
    KQWireStudy.check root s!"body-{n}" xs (Schedule.encode cut xs)
  let x := spike 240
  let y := spike 0
  KQWireStudy.check root "concatenation" (x++x++y++y)
    (Schedule.encode x.length (x++x) ++ Schedule.encode y.length (y++y))
  let batch := [x,x,y,y,x,x]
  KQWireStudy.check root "replace" batch.flatten (frame batch)
