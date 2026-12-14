import RCompress.Prefix.ActiveDirectory
import RCompress.Formats.Zstd.Literals
import RCompress.Formats.Zstd.Frames

open RCompress PrefixCode Threshold Slice Wire Zstd Zstd.Huffman

namespace ZActiveStudy

def verify (B n w total : Nat) : IO Unit := do
  let some t := Packed.prepare B w | throw <| IO.userError "directory"
  let f := Packed.access t B
  let mut peak := 0
  for z in [:1032] do
    let k := if z < 4 then z else if z < 8 then total-1-(z-4) else (z-7)*total/1025
    let path := Slice.extract f 0 1 B k 10
    let lengths := Threshold.realize path
    unless save f 0 B path == k && active lengths == 2+path.sum &&
        active lengths ≤ n do throw <| IO.userError "rank"
    peak := max peak (active lengths)
  if B == 137 then
    let x := Slice.extract f 0 1 B 0 10
    let y := Slice.extract f 0 1 B (2^32) 10
    let a := save f 0 B x
    let b := save f 0 B y
    unless x != y && a == 0 && b == 2^32 && a.toUInt32 == b.toUInt32 do
      throw <| IO.userError "lost collision"
  IO.println s!"{n},{total},{t.directory.size},{t.data.size},{peak}"

def file (all low small : Narrow.Flat) (path : String) : IO Unit := do
  let name := (System.FilePath.mk path).fileName.getD path
  for mode in ["1","3","9","19"] do
    let wire := (← IO.FS.readBinFile (path ++ "." ++ mode ++ ".zst")).toList
    let some (.standard _ blocks _,[]) := readFrame wire | throw <| IO.userError "frame"
    let mut n := 0
    let mut extent := 0
    let mut leaves := 0
    let mut almost := 0
    let mut fits := 0
    let mut largest := 0
    for b in blocks do
      if b.kind != 2 then continue
      let some (h,r) := Literals.readHeader b.payload | throw <| IO.userError "literal"
      if h.kind != 2 then continue
      let some (book,_) := readBook r | throw <| IO.userError "weights"
      let m := active book.widths
      unless (Threshold.profile book.widths).sum+2 == m do throw <| IO.userError "count"
      n := n+1
      largest := max largest m
      if book.widths.length ≤ 129 then extent := extent+1
      if m ≤ 129 then leaves := leaves+1
      if m ≤ 137 then almost := almost+1
      if m ≤ 138 then fits := fits+1
      let t := if m ≤ 129 then low else if m ≤ 138 then small else all
      let budget := if m ≤ 129 then 127 else if m ≤ 138 then 136 else 254
      let size := if m ≤ 138 then 32 else 36
      let limit := if m ≤ 129 then 3105072736 else if m ≤ 138 then 4227706737 else Enumerate.classes
      let code := Packed.key t budget size book
      let some test := Packed.useKey t budget limit code | throw <| IO.userError "range"
      let parse := book.alphabet.parse
      for i in [:2048] do
        let bits := Wire.high 11 i
        unless test bits == (parse bits).map Prod.snd do throw <| IO.userError "engine"
    IO.println s!"{name}.{mode},{n},{extent},{leaves},{almost},{fits},{largest}"

end ZActiveStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "active,classes,directory,data,sampled_peak"
    ZActiveStudy.verify 135 137 32 4091348697
    ZActiveStudy.verify 136 138 32 4227706737
    ZActiveStudy.verify 137 139 36 4367054455
  else
    let some all := Packed.prepare 254 36 | throw <| IO.userError "full"
    let some low := Packed.prepare 127 32 | throw <| IO.userError "direct"
    let some small := Packed.prepare 136 32 | throw <| IO.userError "sparse"
    IO.println "name,books,slots129,active129,active137,active138,largest"
    for path in args do ZActiveStudy.file all low small path
