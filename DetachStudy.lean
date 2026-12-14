import RCompress.Formats.Deflate.DetachWire
import RCompress.Cost.DetachPeak
import RCompress.Formats.Deflate.PacketDecoder

open RCompress LZ Deflate

namespace DetachStudy

def expected (h : Bytes) (ts : List Token) : Bytes := Id.run do
  let mut a := h.toArray
  for t in ts do
    match t with
    | .lit b => a := a.push b
    | .copy d n => for _ in [:n] do a := a.push a[a.size-d]!
  return (a.extract h.length a.size).toList

def fixture (n : Nat) := (List.range n).map fun i =>
  UInt8.ofNat (i*83+i*i/311+17)

def trial (dict : Bytes) (ts : List Token) : IO Unit := do
  let all := expected dict ts
  let fresh := Detach.detached dict.toArray ts
  let c := Detach.meter 0 ts
  unless expected [] fresh == all && (Credit.bill fresh).seed == 0 &&
      c.extra+ts.length == fresh.length && Detach.firstPair dict.toArray ts == all.take 2 do
    throw <| IO.userError "edit"

def oracle : IO Unit := do
  let mut count := 0
  for m in [:9] do
    let dict := fixture m
    for n in [:8] do
      let init := (fixture n).map Token.lit
      for d in [1:m+n+1] do
        for k in [3:31] do
          for ahead in [1,2,3] do
            let ts := init++[.copy d k,.copy ahead 7,.copy (d+1) 6]
            trial dict ts
            count := count+1
  trial [] []
  trial [] [.lit 0]
  IO.println s!"{count} crossing traces and 2 empty or singleton cases"

def report (dir : System.FilePath) (name : String) (dict xs wire : Bytes) : IO Unit := do
  let some v := Bind.read (some dict) 8 xs.length wire | throw <| IO.userError "original"
  let ts := v.tokens
  let fresh := Detach.fresh v
  let c := Detach.meter 0 ts
  let some gz := Detach.gzip (some dict) 8 xs.length wire | throw <| IO.userError "conversion"
  let raw := (gz.drop 10).take (gz.length-18)
  let stored := (Credit.bill ts).seed == 0
  let fixed := Packed.bytesFor fresh
  let dynamic := (Training.raw fresh).length
  unless expected [] fresh == xs && c.extra+ts.length == fresh.length &&
      Streaming.decode xs.length raw == some xs &&
      (if stored then raw == v.raw else raw.length == min fixed dynamic) &&
      (gz.drop (gz.length-8)) == Inspect.trailer v.info do
    throw <| IO.userError s!"mismatch {name}"
  IO.FS.writeBinFile (dir / (name++".gz")) ⟨gz.toArray⟩
  IO.FS.writeBinFile (dir / (name++".bin")) ⟨xs.toArray⟩
  IO.println s!"{name},{xs.length},{ts.length},{fresh.length},{c.reads},{c.emitted},{c.extra},{v.raw.length},{fixed},{dynamic},{raw.length},{gz.length}"
  (← IO.getStdout).flush

def cases (dir : System.FilePath) : IO Unit := do
  for (b,d,n) in [(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,2,5),(1,2,3),
      (1,2,4),(7,11,6),(7,11,7),(7,3,6),(3,4,258),(3,260,258),(3,259,258)] do
    let h := fixture (d+8)
    let ts := (fixture b).map Token.lit ++ [.copy d n,.copy 2 19]
    let xs := expected h ts
    let body := Packed.block 64 ts
    let wire := Zlib.wrap (some h) 3 xs body
    report dir s!"b{b}-d{d}-n{n}" h xs wire
    unless (Detach.gzip none 8 xs.length wire).isNone &&
        (Detach.gzip (some h) 8 (xs.length-1) wire).isNone &&
        (Detach.gzip (some h) 8 xs.length (wire.modify (wire.length-1) (· ^^^ 1))).isNone do
      throw <| IO.userError "invalid control"
  for (name,h) in [("edge",fixture 32768),("same",List.replicate 32768 42)] do
    let ts := Detach.ceiling 127
    let wire := Zlib.wrap (some h) 1 (expected h ts) (Packed.block 64 ts)
    report dir name h (expected h ts) wire

def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

end DetachStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "DetachStudy --oracle | DIR [INPUT.zz...]"
  if dir == "--oracle" then DetachStudy.oracle else
    IO.FS.createDirAll dir
    IO.println "case,message,original_tokens,new_tokens,external,literal,extra,old_raw,fixed,dynamic,new_raw,gzip"
    if files.isEmpty then DetachStudy.cases dir
    for path in files do
      let key := (System.FilePath.mk path).withExtension ""
      DetachStudy.report dir (key.fileName.getD path) (← DetachStudy.load (key.toString++".dict"))
        (← DetachStudy.load (key.toString++".bin")) (← DetachStudy.load path)
