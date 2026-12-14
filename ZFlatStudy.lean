import RCompress.Prefix.BookKeys
import RCompress.Formats.Zstd.Literals
import RCompress.Formats.Zstd.Frames

open RCompress PrefixCode Threshold Slice Wire Zstd Zstd.Huffman
namespace ZFlatStudy

def validate (book : Book) (flat : Narrow.Flat) (B n total : Nat) (i : Nat) : IO Unit := do
  let id := Packed.key flat B n book
  let some engine := Packed.useKey flat B total id | throw <| IO.userError "key"
  unless id.toNat == i do throw <| IO.userError "rank"
  let parse := book.alphabet.parse
  for m in [:12] do
    for x in [:2^m] do
      let bs := Wire.high m x
      unless engine bs == (parse bs).map Prod.snd do throw <| IO.userError "parse"

def exampleBook (ws : List Nat) : IO Book := do
  let h := Dyadic.send (Training.spell ws (Training.top ws))
  let some (book,[]) := readBook h | throw <| IO.userError "book"
  unless book.widths == ws do throw <| IO.userError "assignment"
  return book

def survey (B w n total : Nat) : IO Unit := do
  let reference := direct B w 8
  let d := Packed.table reference
  let some t := Packed.compact d | throw <| IO.userError "directory"
  unless t.directory.size == 3*374 && t.data.size < 65536 &&
      t.directory.size + t.data.size == Packed.payload d do
    throw <| IO.userError "storage"
  let f := Packed.access t B
  let mut probes := 0
  let mut cells := 0
  for j in [:10] do
    for x in [2:min B (2^(j+1))+1] do
      for b in [lo B j x:hi B j x+1] do
        unless f j b x == Slice.lookup reference B j b x do throw <| IO.userError "price"
        probes := probes+1
        if j < 8 then cells := cells+1
  let mut books := 0
  for z in [:1032] do
    let k := if z < 4 then z else if z < 8 then total-1-(z-4) else (z-7)*total/1025
    let path := Slice.extract f 0 1 B k 10
    unless path == Slice.extract (Slice.lookup reference B) 0 1 B k 10 &&
        save f 0 B path == k do throw <| IO.userError "inverse"
    if z < 8 || z%64 == 0 then
      let book ← exampleBook (Threshold.realize path)
      validate book t B n total k
      books := books+1
  unless (Packed.useKey t B total (BitVec.ofNat n total)).isNone do
    throw <| IO.userError "unused key"
  IO.println s!"{B},{t.directory.size},{t.data.size},{probes},{cells},1032,{books},{4095*books}"

def corpus (file : String) (all small : Narrow.Flat) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard _ bs _,[]) := readFrame wire | throw <| IO.userError "source"
    let mut full := 0
    let mut direct := 0
    let mut explicit := 0
    let mut reused := 0
    let mut prior : Option Book := none
    for b in bs do
      if b.kind != 2 then continue
      let some (h,r) := Literals.readHeader b.payload | throw <| IO.userError "literals"
      if h.kind < 2 then continue
      if h.kind == 3 then
        reused := reused+1
        unless prior.isSome do throw <| IO.userError "treeless"
        continue
      let some (book,_) := readBook r | throw <| IO.userError "reader"
      prior := some book
      let key := Packed.key all 254 36 book
      validate book all 254 36 Enumerate.classes key.toNat
      full := full+1
      if (r.headD 0).toNat ≥ 128 then explicit := explicit+1
      if book.widths.length ≤ 129 then
        let code := Packed.key small 127 32 book
        validate book small 127 32 3105072736 code.toNat
        direct := direct+1
    IO.println s!"{name}.{mode},{full},{direct},{explicit},{reused}"

end ZFlatStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "budget,directory,data,prices,fields,ordinals,books,parser_queries"
    ZFlatStudy.survey 254 36 36 Enumerate.classes
    ZFlatStudy.survey 127 32 32 3105072736
  else
    let some full := Packed.prepare 254 36 | throw <| IO.userError "full"
    let some tiny := Packed.prepare 127 32 | throw <| IO.userError "direct"
    IO.println "name,fresh,representable,nibbles,reused"
    for file in args do ZFlatStudy.corpus file full tiny
