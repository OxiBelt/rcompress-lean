import RCompress.Formats.Deflate.PrefixMenu
import RCompress.Cost.LastPeak
import RCompress.Cost.DetachPeak
import RCompress.Formats.Deflate.PacketDecoder
open RCompress Deflate LZ

namespace RefreshStudy

def history (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i*83+i*i/311+17)

def bytes (h : Bytes) (ts : List Token) : Bytes := Id.run do
  let mut a := h.toArray
  for t in ts do
    match t with
    | .lit b => a := a.push b
    | .copy d n => for _ in [:n] do a := a.push a[a.size-d]!
  return (a.extract h.length a.size).toList

def least (ts : List Token) : Nat := Id.run do
  let mut b := 0
  let mut i := 0
  let mut endAt := 0
  for t in ts do
    i := i+1
    if let .copy d _ := t then
      if b < d then endAt := i
    b := b+t.size
  return endAt

def oracle : IO Unit := do
  let mut count := 0
  for m in [:8] do
    let h := history m
    for b in [:7] do
      for d in [1:m+b+1] do
        for n in [3,4,5,7,17,258] do
          let ts := (history b).map Token.lit ++ [.copy d n,.lit 42,.copy (d+1) 7]
          let xs := bytes h ts
          let stop := Credit.stop limits ts
          unless least ts == stop do throw <| IO.userError "last reference"
          for k in [:ts.length+1] do
            let head := bytes h (ts.take k)
            let ok := LZ.decode limits head (ts.drop k) == some (xs.drop head.length)
            unless ok == decide (stop ≤ k) do throw <| IO.userError "cut"
            count := count+1
  IO.println s!"{count} exact prefix thresholds"

def file (dir : System.FilePath) (label : String) (dict xs wire : Bytes) : IO Unit := do
  let some v := Bind.read (some dict) 8 xs.length wire | throw <| IO.userError "input"
  let some part := Refresh.stage v.history v.tokens | throw <| IO.userError "prefix"
  let n := part.1.length
  let k := Credit.stop limits v.tokens
  unless k == least v.tokens && n ≤ 33025 && xs.take n == part.1 &&
      part.2 == v.tokens.drop k do throw <| IO.userError "boundary"
  let cheap := Training.greedy 65536 16
  let exact := Training.shortest 65536 16
  let a := Refresh.replace cheap part
  let b := Refresh.replace exact part
  let raw := Detach.chooseRaw v
  let greedy := Detach.emit a
  let dp := Detach.emit b
  let left := Packed.bytesFor a
  let right := Packed.bytesFor b
  unless bytes [] a == xs && bytes [] b == xs && right ≤ left do
    throw <| IO.userError "parse"
  let chosen := Refresh.pick [cheap,exact] v
  unless chosen.length == min raw.length (min greedy.length dp.length) &&
      Streaming.decode xs.length chosen == some xs do throw <| IO.userError "winner"
  let gz := Repack.gFrame v.info chosen
  IO.FS.writeBinFile (dir / (label++".gz")) ⟨gz.toArray⟩
  IO.FS.writeBinFile (dir / (label++".bin")) ⟨xs.toArray⟩
  IO.println s!"{label},{xs.length},{v.tokens.length},{k},{n},{raw.length},{left},{right},{greedy.length},{dp.length},{chosen.length},{gz.length}"
  (← IO.getStdout).flush

def cases (dir : System.FilePath) : IO Unit := do
  for (label,h,ts) in [("edge",history 32768,Detach.ceiling 127),
      ("same",List.replicate 32768 42,Detach.ceiling 127),
      ("longest",List.replicate 32768 42,Refresh.edge 127),
      ("tiny",history 10,[.copy 7 11,.copy 3 6]),("free",history 11,[.lit 3,.copy 1 4])] do
    let xs := bytes h ts
    file dir label h xs (Zlib.wrap (some h) 2 xs (Packed.block 64 ts))

def read (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

end RefreshStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "RefreshStudy --oracle | DIR [INPUT.zz...]"
  if dir == "--oracle" then RefreshStudy.oracle else
    IO.FS.createDirAll dir
    IO.println "case,message,tokens,cut,prefix_bytes,direct,greedy_fixed,dp_fixed,greedy_best,dp_best,selected,gzip"
    if files.isEmpty then RefreshStudy.cases dir
    for path in files do
      let key := (System.FilePath.mk path).withExtension ""
      RefreshStudy.file dir (key.fileName.getD path) (← RefreshStudy.read (key.toString++".dict"))
        (← RefreshStudy.read (key.toString++".bin")) (← RefreshStudy.read path)
