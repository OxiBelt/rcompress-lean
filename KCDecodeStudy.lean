import RCompress.Formats.Deflate.Coupled.ShortDecode

open RCompress LZ Deflate Deflate.Learned

namespace KCDecodeStudy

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

end KCDecodeStudy
open KCDecodeStudy


def main : IO Unit := do
  let mut menu := (List.finRange 24).map fun j =>
    (Coupled.Catalogue.book j,Coupled.Catalogue.byte j)
  menu := menu ++ [(Coupled.taller,253),(Coupled.smaller,253),(Coupled.wider,253)]
  IO.println "case,byte,raw,zlib,gzip,roundtrip"
  for ((b,x),id) in menu.zipIdx do
    let ts := [Token.lit x]
    let raw := b.raw ts
    let zz := Zlib.wrap none 2 [x] raw
    let gz := Gzip.wrap KCDecodeStudy.header [x] raw
    let tail : Bytes := [127,3,6,88]
    unless readStream .complete 32768 [] 1 (raw++tail) == some ([x],tail) &&
        Zlib.decode none 1 zz == some [x] && Gzip.decode 1 gz == some [x] &&
        zz.length == raw.length+6 && gz.length == raw.length+33 do
      throw <| IO.userError "wrappers"
    IO.println s!"{id},{x.toNat},{raw.length},{zz.length},{gz.length},true"
