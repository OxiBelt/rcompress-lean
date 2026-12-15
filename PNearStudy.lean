import RCompress.Experiments.BidCut
import RCompress.Formats.Deflate.BidWriter
import RCompress.Formats.Deflate.ZeroHeader

open RCompress PrefixCode Deflate Deflate.Describe

namespace PNearStudy

def run (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit := do
  let ts := (Training.shortest 65536 16).tokens [] xs
  let b := BidBook.learn ts
  let a := Training.train ts
  let q := BidBook.bits b ts
  let p := BidBook.bits a ts
  let margin := BidBook.margin ts
  unless p ≤ q && q ≤ p+margin do throw <| IO.userError "quality"
  let c := Zeros.coder
  let raw := BidBook.raw c ts
  let old := Describe.raw c ts
  let best := BidBook.hybrid c ts
  let stream := Gzip.wrap {} xs raw
  unless best.length == min raw.length old.length && Gzip.decode xs.length stream == some xs &&
      Gzip.decode xs.length (Gzip.wrap {} xs best) == some xs do throw <| IO.userError "bytes"
  let ll := PM.active (histogram (Training.llCount ts) (Training.left ts))
  let dd := PM.active (histogram (Training.ddCount ts) (Training.right ts))
  let calls := fun w : List Nat => if w.length < 2 then 0 else (Bid.quick 15 w).2*w.length
  let work := calls ll + calls dd
  IO.FS.writeBinFile (dir / (name++".gz")) ⟨stream.toArray⟩
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩
  IO.println s!"{name},{xs.length},{ts.length},{ll.length},{dd.length},{work},{p},{q},{margin},{(c.encode a).length},{(c.encode b).length},{old.length},{raw.length},{best.length}"
  (← IO.getStdout).flush

end PNearStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/pnear"
  IO.FS.createDirAll dir
  IO.println "input,output,tokens,ll_symbols,dist_symbols,leaf_probes,reference,alternative,margin,ref_header,alt_header,ref_raw,alt_raw,best"
  if args.length ≤ 1 then
    for (name,xs) in [("empty",[]),("single",[4]),("run",List.replicate 4096 0),
        ("alphabet",(List.range 256).map UInt8.ofNat),
        ("tilted",(List.range 129).flatMap fun i => List.replicate (i%7+1) (UInt8.ofNat i))] do
      PNearStudy.run dir name xs
  else
    for f in args.tail do
      PNearStudy.run dir ((System.FilePath.mk f).fileName.getD "file") (← IO.FS.readBinFile f).toList
