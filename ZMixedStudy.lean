import RCompress.Cost.KeyTraffic
import RCompress.Formats.Zstd.Literals
import RCompress.Formats.Zstd.Frames

open RCompress PrefixCode Threshold Slice Wire Zstd Zstd.Huffman

namespace ZMixedStudy

def check (p : Mixed.Plan) : IO Unit := do
  let mut counts := 0
  let mut lex := 0
  let mut active := 0
  let mut cuts := 0
  let mut rejected := 0
  let n := Enumerate.classes
  let edges := [0,1,Mixed.short-1,Mixed.short,Mixed.short+1,n-2,n-1]
  for i in edges ++ ((List.range 4096).map fun k => (k+1)*n/4097) do
    let xs := Slice.extract p.large 0 1 254 i 10
    let a := Mixed.lex p.large xs
    let b := Mixed.put p xs
    let tail := [1,0,253]
    unless Mixed.lexRead p.large (a ++ tail) == some (xs,tail) &&
        Mixed.read p (b ++ tail) == some (xs,tail) && (a.length == 4) == decide (i < Mixed.short) &&
        (b.length == 4) == decide (xs.sum ≤ 135) do
      throw <| IO.userError "roundtrip"
    for k in [:a.length] do
      if (Mixed.lexRead p.large (a.take k)).isSome then throw <| IO.userError "lex cut"
      cuts := cuts+1
    for k in [:b.length] do
      if (Mixed.read p (b.take k)).isSome then throw <| IO.userError "active cut"
      cuts := cuts+1
    if a.length == 4 then lex := lex+1
    if b.length == 4 then
      active := active+1
      let aliasKey := Reserve.emit 4 Mixed.sparse (Mixed.sparse+i)
      if (Mixed.read p aliasKey).isSome then throw <| IO.userError "overlong"
      rejected := rejected+1
    counts := counts+1
  if (Mixed.lexRead p.large (Reserve.emit 4 Mixed.short n)).isSome ||
      (Mixed.read p (Reserve.emit 4 Mixed.sparse (Mixed.sparse+n))).isSome then
    throw <| IO.userError "unused"
  IO.println s!"{counts} keys, {lex} lex short, {active} active short, {cuts} truncations, {rejected} redundant longs"

structure Point where
  name : String
  volume : Nat
  resident : Nat
  probes : Nat

def dominates (a b : Point) :=
  a.volume ≤ b.volume && a.resident ≤ b.resident && a.probes ≤ b.probes &&
  (a.volume < b.volume || a.resident < b.resident || a.probes < b.probes)

def work (p : Mixed.Plan) (file : String) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard _ bs _,[]) := readFrame wire | throw <| IO.userError "source"
    let mut n := 0
    let mut lexKeys := #[]
    let mut activeKeys := #[]
    let mut lexProbes := 0
    let mut activeProbes := 0
    let mut paths := #[]
    for b in bs do
      if b.kind != 2 then continue
      let some (h,r) := Literals.readHeader b.payload | throw <| IO.userError "header"
      if h.kind != 2 then continue
      let some (book,_) := readBook r | throw <| IO.userError "book"
      let xs := Threshold.profile book.widths
      let i := save p.large 0 254 xs
      lexKeys := lexKeys ++ (Mixed.lex p.large xs).toArray
      activeKeys := activeKeys ++ (Mixed.put p xs).toArray
      paths := paths.push xs
      let full := Mixed.probes p.large 0 1 254 i 10
      lexProbes := lexProbes+full
      activeProbes := activeProbes + if xs.sum ≤ 135 then
        Mixed.probes p.small 0 1 135 (save p.small 0 135 xs) 10 else full
      n := n+1
    let mut left := lexKeys.toList
    let mut right := activeKeys.toList
    for xs in paths do
      let some (a,ls) := Mixed.lexRead p.large left | throw <| IO.userError "lex"
      let some (b,rs) := Mixed.read p right | throw <| IO.userError "active"
      unless xs == a && xs == b do throw <| IO.userError "language"
      left := ls
      right := rs
    unless left.isEmpty && right.isEmpty do throw <| IO.userError "trailing data"
    let choices : List Point :=
      [⟨"independent",7*n,0,0⟩,⟨"fixed",5*n,57050,lexProbes⟩,
       ⟨"lex",lexKeys.size,57050,lexProbes⟩,⟨"active",activeKeys.size,57050+23249,activeProbes⟩]
    for a in choices do
      let keep := !choices.any fun b => dominates b a
      IO.println s!"{name},{mode},{n},{a.name},{a.volume},{a.resident},{a.probes},{keep}"

end ZMixedStudy

def main (args : List String) : IO Unit := do
  let some p := Mixed.build | throw <| IO.userError "prepare"
  if args.isEmpty then return ← ZMixedStudy.check p
  IO.println "input,level,books,method,key_bytes,shared_bytes,price_queries,frontier"
  for file in args do ZMixedStudy.work p file
