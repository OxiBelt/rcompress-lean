import RCompress.Formats.Zstd.WidthVisit
import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.LiteralEncode

open RCompress Zstd

namespace ZWidthStudy

def codeBlock (last : Bool) (lit : Bytes) : Block :=
  let data := lit ++ Group.pack []
  ⟨last,2,data.length,data⟩

def short : IO Unit := do
  let description := Huffman.directWeights [3,2,1]
  let some (book,[]) := Huffman.readBook description | throw <| IO.userError "description"
  let mut frames := 0
  let mut probes := 0
  let mut read := 0
  for n in [:31] do
    for four in [false,true] do
      if four && n < 6 then continue
      let pool := (List.range n).map fun i => (i%4).toUInt8
      let fresh := codeBlock false (Literals.fresh book description four pool)
      let second := codeBlock true (Literals.reuse book four pool.reverse)
      let data := plainHeader.bytes ++ fresh.bytes ++ second.bytes
      unless SplitReplay.decode http (2*n) data == some (pool ++ pool.reverse) do
        throw <| IO.userError "source"
      frames := frames+1
      -- Check at the inner layer so incomplete streams reach the width reader.
      for (prior,b) in [(none,fresh),(some book,second),(none,second)] do
        for j in [:b.payload.length+1] do
          let ys := b.payload.take j
          for x in [ys,ys.set (j-2) 0] do
            let result := Literals.Validation.inspect prior n x
            let actual := Literals.read prior n x
            unless (result.map (fun r => (r.1,r.2.1.map (·.widths),r.2.2))) ==
                actual.map (fun r => (r.1.length,r.2.1.map (·.widths),r.2.2)) do
              throw <| IO.userError "literal section"
            probes := probes+1
            if result.isSome then read := read+1
      for k in [2*n-1,2*n] do
        unless Inspect.Width.size http k data == (SplitReplay.decode http k data).map List.length do
          throw <| IO.userError "frame"
  IO.println s!"{frames} frames, {probes} inner queries, {read} accepted"

def corpus (file : String) : IO Unit := do
  let expected := (← IO.FS.readBinFile file).toList
  let n := expected.length
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard _ bs _,[]) := readFrame wire | throw <| IO.userError "frame"
    let h := { plainHeader with wd := 104 }
    let stripped := h.bytes ++ bs.flatMap Block.bytes
    unless Inspect.Width.size http n stripped == some n &&
        (Inspect.Width.size http (n-1) stripped).isNone &&
        SplitReplay.decode http n stripped == some expected && Inspect.Width.size http n wire == some n do
      throw <| IO.userError "size"
    let mut prior := none
    let mut fresh := 0
    let mut reuse := 0
    let mut one := 0
    let mut four := 0
    let mut bits := 0
    let mut raw := 0
    let mut runs := 0
    let mut keys : Std.HashSet Nat := {}
    let mut books : Std.HashSet (List Nat) := {}
    for b in bs do
      if b.kind != 2 then continue
      let some (header,_) := Literals.readHeader b.payload | throw <| IO.userError "header"
      let some (pool,next,_) := Literals.read prior 131072 b.payload | throw <| IO.userError "pool"
      prior := next
      if header.kind == 0 then raw := raw+header.size
      else if header.kind == 1 then runs := runs+header.size
      else
        let some book := next | throw <| IO.userError "unused book"
        keys := keys.insert (PrefixCode.Threshold.pack book.widths).toNat
        books := books.insert book.widths
        if header.kind == 2 then fresh := fresh+1 else reuse := reuse+1
        if header.four then four := four+header.size else one := one+header.size
        let widths := book.widths.toArray
        for x in pool do bits := bits+widths[x.toNat]!
    IO.println s!"{name}.{mode},{n},{bs.length},{raw},{runs},{one},{four},{bits},{fresh},{reuse},{books.size},{keys.size}"
    (← IO.getStdout).flush

end ZWidthStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZWidthStudy.short
  IO.println "name,n,blocks,raw,rle,single,four,bits,fresh,reuse,books,signatures"
  for file in args do ZWidthStudy.corpus file
