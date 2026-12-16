import RCompress.Formats.Deflate.Coupled.NibbleVectors

open RCompress LZ Deflate Deflate.Coupled Deflate.Coupled.Nibble

namespace KNWireStudy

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

end KNWireStudy
open KNWireStudy



def exportOne (root : System.FilePath) (tag : String) (a : Window)
    (n : Nat) (h : Zlib.Header) : IO Unit := do
  let xs := (List.range n).map (fun i => restore a ((i*7+i/11)%15))
  let raw := (Nibble.store a xs).toList
  let d := if h.preset then some ((List.range 512).map UInt8.ofNat) else none
  let zz := frame h d xs raw
  let gz := Gzip.wrap KNWireStudy.header xs raw
  unless strict .two n raw == some xs && gzip .biased n gz == some xs &&
      zlib .all d n zz == some xs && Zlib.decode d n zz == some xs &&
      (!h.preset || (zlib .two none n zz).isNone) do
    throw <| IO.userError s!"round trip {tag}"
  save root s!"{tag}.bin" xs
  save root s!"{tag}.raw" raw
  save root s!"{tag}.gz" gz
  save root s!"{tag}.zz" zz
  if let some dict := d then save root s!"{tag}.dict" dict
  IO.println s!"{tag},{a.val},{n},{raw.length},{gz.length},{zz.length},{h.info},{h.level},{h.preset},{h.check},{hex raw}"

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/nibble-wire"
  IO.FS.createDirAll root
  IO.println "case,origin,input,raw,gzip,zlib,cinfo,level,preset,check,raw_hex"
  for a in List.finRange 242 do
    exportOne root s!"w{a.val}" a (31+a.val%2) (Zlib.Header.make (a.val%4) false)
  let mut count := 0
  for i in [:8] do
    for level in [:4] do
      for flag in [false,true] do
        for check in [:32] do
          let h : Zlib.Header := ⟨i,level,flag,check⟩
          if (256*h.cmf+h.flags)%31 != 0 then continue
          exportOne root s!"h{count}" 48 (32+i) h
          count := count+1
  unless count == 66 do throw <| IO.userError "header inventory"
