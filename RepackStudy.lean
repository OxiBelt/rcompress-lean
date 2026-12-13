import RCompress.Formats.Deflate.RepackLimits
import RCompress.Experiments.OptionalHeaders
import RCompress.Formats.Zlib.ZlibCopy
open RCompress Deflate Inspect Repack

namespace RepackStudy

def persist (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit :=
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩

def extract (bs : Bytes) (start stop : Nat) :=
  (bs.drop start).take (bs.length-start-stop)

def pair (dir : System.FilePath) (name : String) (gz zz : Bytes) (n : Nat)
    (oldG oldZ : Bytes) : IO Unit := do
  let some z := toZlib 8 n 1 gz | throw <| IO.userError s!"zlib {name}"
  let some g := toGzip none 8 n zz | throw <| IO.userError s!"gzip {name}"
  unless extract z 2 4 == oldG && extract g 10 8 == oldZ do throw <| IO.userError "raw"
  let exponent := z.head!.toNat/16
  persist dir (name++".zz") z
  persist dir (name++".gz") g
  IO.println s!"{name},{n},{gz.length},{z.length},{zz.length},{g.length},{exponent},{2^(8+exponent)}"
  (← IO.getStdout).flush

def data (n : Nat) := (List.range n).map fun i => UInt8.ofNat (i*83+i*i/9+2)

def vectors (dir : System.FilePath) : IO Unit := do
  for d in [1,255,256,257,511,512,513,1024,1025,2048,2049,4096,4097,8192,8193,16384,16385,32768] do
    let h := data d
    let xs := LZ.appendCopy h.toArray d 258 |>.toList
    let header := Experiments.OptionalHeaders.metadata (d%32) false
    let body := Gzip.Symbolic.raw h d 258
    let gz := Gzip.wrap header xs body
    let zz := Zlib.wrap none 0 xs body
    let salt := data 5
    let unused := Zlib.wrap (some salt) 2 xs body
    let expected := Gzip.wrap {} xs body
    let n := xs.length
    let key := s!"copy-{d}"
    persist dir (key++".bin") xs
    let some out := toZlib 1 n 1 gz | throw <| IO.userError "header"
    let some best := (List.range 8).find? (fun i => d ≤ 2^(8+i)) | throw <| IO.userError "cap"
    unless best == out.head!.toNat/16 &&
        toGzip (some salt) 8 n unused == some expected &&
        toGzip none 8 n unused == none &&
        toGzip none 8 n out == some expected do throw <| IO.userError s!"reuse {d}"
    let some live := Zlib.Symbolic.encode true h d 258 | throw <| IO.userError "preset"
    unless (toGzip (some h) 8 258 live).isNone && (Zlib.decode (some h) 258 live).isSome do
      throw <| IO.userError "history requirement"
    pair dir key gz zz n body body
  for pad in [:64] do
    let body := (Wire.pack (fixedBlock true [])).modify 1 (fun x => x ||| UInt8.ofNat (4*pad))
    let gz := Gzip.wrap {} [] body
    let zz := Zlib.wrap none 1 [] body
    unless (toZlib 8 0 1 gz).map (extract · 2 4) == some body &&
        toGzip none 8 0 zz == some gz do throw <| IO.userError "padding"

def oracle : IO Unit := do
  let mut pairs := 0
  let mut refusals := 0
  for i in [:32] do
    let xs := data (2*i)
    let tokens := xs.map LZ.Token.lit
    for body in [store xs,Wire.pack (fixedBlock true tokens),Wire.pack (denseBlock true tokens)] do
      let n := xs.length
      let gz := Gzip.wrap (Experiments.OptionalHeaders.metadata i false) xs body
      let zz := Zlib.wrap none 1 xs body
      for r in [0,1,8,57] do
        let z := toZlib r n 2 gz
        let g := toGzip none r n zz
        unless z == withZlib r n 2 gz && g == withGzip none r n zz &&
            z.bind (Zlib.decode none n) == some xs && g.bind (Gzip.decode n) == some xs do
          throw <| IO.userError "one-pass"
        pairs := pairs+1
      for broken in [gz.dropLast,gz++gz,gz++[0],gz.modify (gz.length-8) (· ^^^ 1)] do
        unless (toZlib 8 (n*2) 1 broken).isNone do throw <| IO.userError "gzip reject"
        refusals := refusals+1
      for broken in [zz.dropLast,zz++[0],zz.modify (zz.length-1) (· ^^^ 1)] do
        unless (toGzip none 8 (n*2) broken).isNone do throw <| IO.userError "zlib reject"
        refusals := refusals+1
  IO.println s!"{pairs} bidirectional pairs, {refusals} corrupted or non-single inputs"

def report (dir : System.FilePath) (files : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "case,n,gzip_in,zlib_out,zlib_in,gzip_out,info,window"
  if files.isEmpty then vectors dir
  for path in files do
    let n := (← IO.FS.readBinFile path).size
    let gz := (← IO.FS.readBinFile (path++".6.gz")).toList
    let zz := (← IO.FS.readBinFile (path++".6.zz")).toList
    pair dir ((System.FilePath.mk path).fileName.getD path) gz zz n (extract gz 10 8) (extract zz 2 4)

end RepackStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => RepackStudy.oracle
  | dir::files => RepackStudy.report dir files
  | _ => throw <| IO.userError "RepackStudy --oracle | DIR [FILE...]"
