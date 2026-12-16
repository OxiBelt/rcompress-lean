import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.DistanceVectors

open RCompress LZ Deflate Deflate.Learned

namespace JWrapStudy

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

end JWrapStudy
open JWrapStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/learned-distance"
  IO.FS.createDirAll root
  let v := Extreme.source
  let ts := Extreme.path
  let raw := Extreme.model.raw ts
  let gz := Gzip.wrap JWrapStudy.header v raw
  let zz := Zlib.wrap none 2 v raw
  unless Gzip.decode v.length gz == some v && Zlib.decode none v.length zz == some v &&
      inflate v.length raw == some v do throw <| IO.userError "wrappers"
  save root "peak.bin" v
  save root "peak.raw" raw
  save root "peak.gz" gz
  save root "peak.zz" zz
  IO.println "name,source,tokens,raw,gzip,zlib,deflate_hex"
  IO.println s!"peak,{v.length},{ts.length},{raw.length},{gz.length},{zz.length},{hex raw}"
