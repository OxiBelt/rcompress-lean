import RCompress.Formats.Zstd.Templates.TemplateVectors

open RCompress Zstd Huffman Templates

namespace KPWireStudy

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

end KPWireStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-windows"
  IO.FS.createDirAll root
  IO.println "case,plain,frame,window"
  for a in List.finRange 241 do
    let x := (List.range 45).map (fun i => Pairs.restore a ((i+7*i/11)%16))
    let y := (List.range 47).map (fun i => Pairs.restore a ((3*i+5)%16))
    KPWireStudy.check root s!"start-{a.val}" (x++y) (install a x y)
  KPWireStudy.check root "tie-raw" (Tie.xs++Tie.xs) Tie.localFrame
  KPWireStudy.check root "tie-planned" (Tie.xs++Tie.xs) Tie.globalFrame
  for n in [6,7,8,9,10,11,12,13,1023,1024,1025,16383,16384,16385] do
    let xs := (List.range n).map (fun i => Pairs.restore 240 ((i*7+i/3)%16))
    KPWireStudy.check root s!"four-{n}" xs (forced 240 xs)
  for (src,id) in [Group.identity,Group.greedy 128 8].zipIdx do
    let xs := (List.range 550).map (fun i => UInt8.ofNat (97+(i*i+i/4)%16))
    KPWireStudy.check root s!"parser-{id}" xs (Templates.build plain src 128 xs)
