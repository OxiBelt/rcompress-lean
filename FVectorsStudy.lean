import RCompress.Formats.Deflate.JointVectors

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FVectorsStudy

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

def header : Gzip.Header :=
  { base := {flags := 30},extra := [65,66,2,0,7,9],name := [97,98],comment := [75] }

theorem valid_header : header.Valid := by
  simp [header,Gzip.Header.Valid,Gzip.Base.Valid,Gzip.Base.flag,Gzip.Extra,Gzip.Text]
  all_goals decide +kernel

def save (root : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨xs.toArray⟩

def test (root : System.FilePath) (id w : Nat) (preset : Option Bytes) (v : Bytes) :
    IO Unit := do
  let h := preset.getD []
  let r : Request := ⟨h,v,47,if v.length > 80 then 1 else 64,w,64⟩
  let found := blocks r .span
  unless !found.isEmpty do throw <| IO.userError "no block"
  for (x,i) in found.zipIdx do
    let base := s!"f{id}-w{w}-{i}"
    let raw := JointFixed.write x
    let zz := JointFixed.zlib preset (id%4) r x
    unless inflateFixed h v.length raw == some v && Zlib.decode preset v.length zz == some v do
      throw <| IO.userError "fixed or zlib"
    save root (base++".bin") v
    save root (base++".raw") raw
    save root (base++".zz") zz
    let mut gz := []
    if let some dict := preset then
      save root (base++".dict") dict
    else
      gz := JointFixed.gzip (if id%2 == 0 then {} else header) r x
      unless Gzip.decode v.length gz == some v do throw <| IO.userError "gzip"
      save root (base++".gz") gz
    let lag := Rebase.Buffer.lag (x.tasks w 64)
    IO.println s!"{base},{v.length},{h.length},{r.depth},{x.price.1},{raw.length},{x.price.2},{lag},{zz.length},{gz.length},{hex raw}"

end FVectorsStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/joint-fixed-vectors"
  IO.FS.createDirAll root
  IO.println "name,input,preset,depth,bits,bytes,issues,lag,zlib_bytes,gzip_bytes,raw_hex"
  let rows : List (Option Bytes × Bytes) :=
    [(none,[]),(none,[0,143,144,255]),(none,Joint.Standalone.bytes),
     (none,"123456789".toUTF8.data.toList),(none,List.replicate 24 65),
     (none,"abcdeabcdeabcdefabcdeABC".toUTF8.data.toList),
     (some [1,2,3,4],[1,2,3,4,1,2,3,4,1,2,3,4]),
     (some ("bookkeeper".toUTF8.data.toList),"keeperbookkeeper".toUTF8.data.toList),
     (none,List.replicate 259 90)]
  for ((h,v),id) in rows.zipIdx do
    for w in [4,8] do FVectorsStudy.test root id w h v
