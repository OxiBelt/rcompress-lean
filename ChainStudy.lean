import RCompress.Cost.JoinWork
import RCompress.Experiments.SmallTrees
import RCompress.Formats.Gzip.Member

open RCompress Wire LZ Deflate Splice
open RCompress.Deflate.Splice.Align (Chunk Action Metric Quote)

namespace ChainStudy

def fixed (n : Nat) := Piece.fixed (body fixedLL fixedD (List.replicate n (.lit 255)))

def examples : List Chunk :=
  [⟨[fixed 0],1⟩,⟨[fixed 1],5⟩,
   ⟨[fixed 2,.stored [true,true,true] [7,8],fixed 5],13⟩,
   ⟨[.stored [] [1,2,3],fixed 4],0⟩]

def tapes : Nat → List (List Chunk)
  | 0 => [[]]
  | n+1 => (tapes n).flatMap fun xs => examples.map (·::xs)

def dyn := Piece.dynamic ((Short.encoded .four).drop 3)

def pads : List (List Piece) :=
  [[],[Align.ten],[Align.ten,Align.ten],List.replicate 3 Align.ten,
    [Align.raw],[dyn],[Align.raw,Align.ten]]

/-- Price concrete emitted bits with extra unaligned choices.
    This test never uses the optimizer's position summaries. -/
def brute (pos work count : Nat) : List Chunk → List Metric
  | [] => [⟨(pos+7)/8,work,count⟩]
  | x::xs => pads.flatMap fun pad =>
    let q := pos+(encode pos pad).length
    let after := q+(encode q x.data).length
    brute after (work+(if q%8 == 0 then 0 else x.weight)) (count+pad.length) xs

def check (p : Nat) (xs : List Chunk) : IO (Nat × Nat) := do
  let actual := Align.routes xs p
  let moves := Align.catalogue (Align.residue p) (xs.map Align.prepare)
  let all := brute p 0 0 xs
  unless actual.length ≤ Align.width xs.length && actual.all (fun x => moves.contains x) &&
      all.all (fun y => actual.any (fun x => x.score.le y)) do
    throw <| IO.userError "coverage"
  for q in actual do
    let some (data,state) := Align.play p xs q.commands | throw <| IO.userError "reconstruction"
    unless all.contains q.score && Align.metric p state == q.score &&
        (p+(encode p data).length+7)/8 == q.score.bytes &&
        actual.all (fun y => !(decide (y.score.le q.score)) || y == q) do
      throw <| IO.userError "optimality"
  return (all.length,actual.length)

def oracle : IO Unit := do
  let mut tests := 0
  let mut wires := 0
  let mut scores := 0
  for n in [:4] do
    for xs in tapes n do
      for p in [:8] do
        let (full,count) ← check p xs
        tests := tests+1
        wires := wires+full
        scores := scores+count
  IO.println s!"{tests} frontiers, {wires} layouts, {scores} nondominated triples"

def read (f : String) : IO Bytes := do return (← IO.FS.readBinFile f).toList
def name (f : String) := (System.FilePath.mk f).fileName.getD "missing"
def flags (xs : List Action) := String.ofList (xs.map fun
  | .direct => 'd'
  | .stored => 's'
  | .fixed => 'f')

def record (dir : System.FilePath) (key : String) (input : Bytes) (xs : List Chunk) :
    IO Unit := do
  let mut rows := Align.lastRows
  let mut visits := 0
  let mut peak := 1
  let mut seen := 0
  let mut baseline := 0
  for f in (xs.map Align.prepare).reverse do
    baseline := baseline+(f.bits+7)/8
    visits := visits+Align.stages rows f List.length
    rows := Align.layer f rows
    for row in rows.toList do peak := max peak row.length
  let winners := Align.routes xs
  unless winners == rows[0] && !winners.isEmpty do throw <| IO.userError "grid"
  IO.FS.writeBinFile (dir / (key++".bin")) ⟨input.toArray⟩
  for q in winners do
    let some bs := Align.send xs q | throw <| IO.userError "output"
    unless bs.length == q.score.bytes do throw <| IO.userError "bytes"
    let out := Gzip.wrap {} input bs
    IO.FS.writeBinFile (dir / (key++"-"++toString seen++".gz")) ⟨out.toArray⟩
    IO.println s!"{key},{input.length},{xs.length},{baseline},{visits},{peak},{winners.length},{flags q.commands},{bs.length},{q.score.shifts},{q.score.blocks}"
    seen := seen+1
  (← IO.getStdout).flush

def source (f : String) (level : Nat) (n : Nat) : IO Chunk := do
  let raw ← read (f++s!".{level}.raw")
  let some (ps,s) := rawRead .complete 32768 0 n raw | throw <| IO.userError f
  unless s.size == n do throw <| IO.userError "input count"
  return ⟨ps,ceiling (lead ps)⟩

def study (dir : System.FilePath) (paths : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "workload,output,components,independent,proposals,peak,plans,choices,bytes,shifted,fillers"
  if paths.isEmpty then
    for n in [3,5,7,11] do
      let chunks := (List.range n).map fun i =>
        Chunk.mk [fixed (i%7)] (1+(17*i+3*i*i)%71)
      let data := (List.range n).flatMap fun i => List.replicate (i%7) (255 : UInt8)
      record dir s!"trial{n}" data chunks
    return
  let mut full := #[]
  let mut chunks := #[]
  for f in paths do
    let xs ← read f
    let middle ← source f 6 xs.length
    let group := [← source f 1 xs.length,middle,← source f 9 xs.length]
    record dir (name f) (xs++xs++xs) group
    full := full.push xs
    chunks := chunks.push middle
  record dir "forward" full.toList.flatten chunks.toList
  record dir "reverse" full.toList.reverse.flatten chunks.toList.reverse

end ChainStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => ChainStudy.oracle
  | dir::files => ChainStudy.study dir files
  | _ => throw <| IO.userError "ChainStudy --oracle | DIR [FILE...]"
