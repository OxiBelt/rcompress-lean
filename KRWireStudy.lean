import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RobustVectors

open RCompress Zstd Huffman Templates Templates.Schedule Templates.Schedule.Robust

namespace KRWireStudy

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

end KRWireStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-risk"
  IO.FS.createDirAll root
  IO.println "case,plain,frame,window"
  for n in [:41] do
    let ps := Cycle.source n
    KRWireStudy.check root s!"cycle-{n}" ps.flatten.flatten (Robust.wire 6 ps)
  for h in [0,1,2,3,7,15] do
    for k in [1,3,11] do
      let xs := (Adverse.input h (k+1)).flatten
      for cap in [0,6] do
        KRWireStudy.check root s!"delayed-{h}-{k}-{cap}" xs (Robust.encode cap (h+1) 38 xs)
  let p := [Nested.both,Nested.right]
  for (tail,k) in [[Nested.left],[Nested.right]].zipIdx do
    KRWireStudy.check root s!"fork-{k}" (p++tail).flatten (respond p tail)
  KRWireStudy.check root "premium" (costly++spike 240) (respond [costly] [spike 240])
  KRWireStudy.check root "series" (costly++Tie.xs++Tie.xs)
    (Robust.encode 6 1 26 costly ++ Robust.encode 0 1 38 (Tie.xs++Tie.xs))
