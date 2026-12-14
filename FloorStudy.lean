import RCompress.Algorithms.HeaderDP
import RCompress.Experiments.SmallTrees
import RCompress.Cost.CompleteFloor
import RCompress.Formats.Gzip.Member

open RCompress Wire LZ Deflate

namespace FloorStudy

def showCase (dir : System.FilePath) (c : Short.Case) : IO Unit := do
  let bits := Short.encoded c
  let raw := pack bits
  let broad := Deflate.readStream .canonical 32768 [] 0 raw
  let narrow := inflate 0 raw
  let some (b,tail) := Dynamic.readHeader (Short.rule c) (bits.drop 3) |
    throw <| IO.userError "metadata"
  let header := bits.length - tail.length - 3
  let complete := c != .sparse
  unless b.literals == Short.ll c && b.distances == Short.dd c &&
      header == Short.price c && tail.length == Short.ending c &&
      broad == some ([],[]) && narrow.isSome == complete do
    throw <| IO.userError "tree"
  let some best := Dynamic.DP.optimize (Short.table c).alphabet none (b.literals++b.distances) |
    throw <| IO.userError "no width program"
  let price := Dynamic.Script.price (Short.table c) (Short.program c)
  unless best.length == price do throw <| IO.userError "minimum"
  let label := toString (Short.ending c)
  IO.FS.writeBinFile (dir / (label++".raw")) ⟨raw.toArray⟩
  IO.FS.writeBinFile (dir / (label++".gz")) ⟨(Gzip.wrap {} [] raw).toArray⟩
  IO.println s!"{label},{(Short.h c).length},{price},{header},{bits.length},{raw.length},{complete}"

end FloorStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "FloorStudy DIR"
  IO.FS.createDirAll dir
  IO.println "end_width,meta_widths,commands,header,block,bytes,complete"
  for c in Short.casesList do FloorStudy.showCase dir c
