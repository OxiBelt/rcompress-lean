import RCompress.Formats.Deflate.Coupled.TinyWires

open RCompress LZ Deflate Deflate.Learned

namespace KCWiresStudy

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

end KCWiresStudy
open KCWiresStudy


def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/coupled-literals"
  IO.FS.createDirAll root
  IO.println "case,byte,bits,raw,zlib,gzip,raw_hex"
  for ((b,x),id) in Coupled.samples.zipIdx do
    let ts := [Token.lit x]
    let v := [x]
    let raw := b.raw ts
    let gz := Gzip.wrap KCWiresStudy.header v raw
    let zz := Zlib.wrap none 2 v raw
    unless Gzip.decode 1 gz == some v && Zlib.decode none 1 zz == some v &&
        inflate 1 raw == some v do throw <| IO.userError "verify"
    save root s!"{id}.bin" v
    save root s!"{id}.raw" raw
    save root s!"{id}.gz" gz
    save root s!"{id}.zz" zz
    IO.println s!"{id},{x.toNat},{b.bitCount ts},{raw.length},{zz.length},{gz.length},{hex raw}"
