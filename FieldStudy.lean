import RCompress.StudyBase

open RCompress Zstd Zstd.Huffman Huffman.Fields

inductive Kind where
  | plain | ordinal | shared | dense | smallest
  deriving BEq, Repr, Inhabited

def Kind.name : Kind → String
  | .plain => "plain"
  | .ordinal => "ordinal"
  | .shared => "shared"
  | .dense => "sparse"
  | .smallest => "smallest"

def modes := [Kind.plain,.ordinal,.shared,.dense,.smallest]

def kind (b : Book) (k : Kind) : Kind :=
  if k == .smallest then
    if variableSize b < min (sharedSize b) (independentSize b) then .dense
    else if sharedSize b < independentSize b then .shared else .ordinal
  else k

structure Stats where
  count : Nat := 0
  sum : Nat := 0
  peak : Nat := 0
  symbols : Nat := 0
  loads : Nat := 0
  tests : Nat := 0
  deriving Inhabited

def Stats.better (a b : Stats) : Bool :=
  a.peak ≤ b.peak && a.sum ≤ b.sum && a.loads ≤ b.loads && a.tests ≤ b.tests &&
    (a.peak < b.peak || a.sum < b.sum || a.loads < b.loads || a.tests < b.tests)

def tests (t : Array Fields.Band) (v lo hi : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if hi ≤ lo then 0
    else
      let mid := (lo+hi+1)/2
      1 + if v ≤ (Fields.get t mid).maxID.toNat then tests t v mid hi n
        else tests t v lo (mid-1) n

def addBook (scores : Array Stats) (b : Book) (xs : Bytes) : IO (Array Stats) := do
  let direct := standalone b
  let shared := share b
  let packed := dense b
  let chosen := plan b
  let original := Forward.table b
  for i in [:258] do
    let expected := PrefixCode.Numerals.lookup original i
    unless fieldAt direct i == expected && shared.field i == expected && packed.field i == expected &&
        chosen.lookup i == expected do throw <| IO.userError "field mismatch"
  let mut three := 0
  let mut queries := 0
  for x in xs do
    let i := x.toNat
    let some id := shared.letters[i]? | throw <| IO.userError "unknown literal"
    three := three + (decide (16 < (11*i)%8+11)).toNat
    queries := queries + tests shared.directory id.toNat 0 b.depth 4
  let n := xs.length
  let mut out := scores
  for h : j in [:modes.length] do
    let (bytes,reads,branches) := match kind b modes[j] with
      | .plain => (2*b.widths.length,2*n,0)
      | .ordinal => (direct.size,2*n+three,0)
      | .shared => (shared.letters.size + 2*shared.directory.size,2*n+queries,queries)
      | .dense => (packed.size,3*n+queries,queries)
      | .smallest => (0,0,0)
    if modes[j] == .smallest then
      unless bytes == chosen.size && bytes ≤ 278 do throw <| IO.userError "size"
    out := out.modify j fun a =>
      ⟨a.count+1,a.sum+bytes,max a.peak bytes,a.symbols+n,a.loads+reads,a.tests+branches⟩
  return out

def report (file parser : String) (out : Array Stats) : IO Unit := do
  for j in [:out.size] do
    let a := out[j]!
    let keep := !out.any (·.better a)
    IO.println s!"{file},{parser},{modes[j]!.name},{a.count},{a.symbols},{a.sum},{a.peak},{a.loads},{a.tests},{keep}"
  (← IO.getStdout).flush

def collect (name parser : String) (src : Group.Source) (xs : Bytes) : IO Unit := do
  let e := Group.withTrees Forward.scheme src
  let mut left := xs
  let mut state := noTracks
  let mut scores := Array.replicate modes.length ({} : Stats)
  let chunks := Group.turns xs 131072 + 1
  for i in [:chunks] do
    let (part,tail) := left.splitAt 131072
    left := tail
    let (raw,next) := Group.pick e state part (i+1 == chunks)
    state := next
    if raw.kind != 2 || (raw.payload.headD 0).toNat%4 < 2 then continue
    let some b := next.tree | throw <| IO.userError "missing table"
    scores ← addBook scores b (Group.literals src part)
  report name parser scores

def vector (k : Nat) (kind : String) (four : Bool) : IO Unit := do
  unless 1 ≤ k && k ≤ 11 do throw <| IO.userError "choose a depth in 1..11"
  let desc := Dyadic.send (Training.spell (witness k) k)
  let some (book,[]) := readBook desc | throw <| IO.userError "bad witness"
  let source := (List.range book.widths.length).map UInt8.ofNat ++ List.replicate 256 0
  if kind == "source" then return ← (← IO.getStdout).write ⟨source.toArray⟩
  let table ← match kind with
    | "ordinal" => pure (Plan.regular (.independent (standalone book)))
    | "shared" => pure (Plan.regular (.directory (share book)))
    | "sparse" => pure (Plan.packed (dense book))
    | "smallest" => pure (plan book)
    | _ => throw <| IO.userError "choose ordinal, shared, sparse or smallest"
  let some p := Forward.price book source four | throw <| IO.userError "unsupported"
  let data := desc ++ table.write source p
  let body := Literals.header 2 source.length data.length four ++ data ++ [0]
  let out := plainHeader.bytes ++ Block.bytes ⟨true,2,body.length,body⟩
  unless Zstd.decode http source.length out == some source do throw <| IO.userError "frame mismatch"
  (← IO.getStdout).write ⟨out.toArray⟩

def main (args : List String) : IO Unit := do
  if let ["--witness",k,mode,streams] := args then
    return ← vector (k.toNat?.getD 0) mode (streams == "four")
  IO.println "input,parser,mode,tables,symbols,table_bytes,peak_bytes,load_slots,threshold_checks,frontier"
  if args.isEmpty then
    for (name,book) in [("tall",tall),("flat",Training.flat),("narrow",Training.book [0,1]),
        ("gaps",Training.book [0,255]),("corner",Forward.corner)] do
      let input := ((List.range book.widths.length).filter (fun i =>
        0 < PrefixCode.width book.widths i)).map UInt8.ofNat
      report name "all" (← addBook (Array.replicate modes.length {}) book input)
  for path in args do
    let data := (← IO.FS.readBinFile path).toList
    let name := (System.FilePath.mk path).fileName.getD path
    collect name "identity" Group.identity data
    collect name "greedy" (Group.greedy 65536 16) data
    collect name "dp" (Estimate.source 258 65536 16) data
