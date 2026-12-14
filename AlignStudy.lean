import RCompress.Experiments.AlignTrap
import RCompress.Experiments.SmallTrees
import RCompress.Formats.Gzip.Member

open RCompress Wire Deflate Splice

namespace AlignStudy

def sample (c : Short.Case) := Piece.dynamic ((Short.encoded c).drop 3)

def programs (xs : List Piece) : Nat → List (List Piece)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap (fun x => (programs xs k).map (x::·))

def optimum (pos cap : Nat) (plans : List (List Piece)) :=
  plans.foldl (fun (best : Option Nat) pad =>
    let n := (encode pos pad).length
    if pad.length ≤ cap && (pos+n)%8 == 0 then some (min n (best.getD n)) else best) none

def oracle : IO Unit := do
  let mut count := 0
  let mut cases := 0
  let mut valid := 0
  for broad in [false,true] do
    let alphabet := [Align.raw,Align.ten] ++ (if broad then Short.casesList else
      Short.casesList.drop 1).map sample
    let plans := programs alphabet 4
    for p in [:8] do
      for budget in [:5] do
        let best := optimum p budget plans
        let chosen := (Align.select p budget).map (fun a => (encode p (Align.pieces p a)).length)
        unless best == chosen do throw <| IO.userError "minimum"
        cases := cases+1
        count := count+plans.length
  for i in [:8] do
    let x : Bytes := List.replicate i 255
    let left := pack (fixedBlock true (x.map LZ.Token.lit))
    let p := 10+9*i
    for r in [:64] do
      let right := (pack (fixedBlock true [])).modify 1 (fun x => x ||| UInt8.ofNat (4*r))
      for cap in [:4] do
        let test := Align.link .complete 32768 0 i cap left right
        unless test.isSome == (cap > 0 || p%8 == 0) do throw <| IO.userError "cap"
        if let some out := test then
          unless out.drop (out.length-right.length) == right && inflate i out == some x do
            throw <| IO.userError "padding"
          valid := valid+1
  let right := pack (fixedBlock true [.copy 1 3])
  let good := store [42]
  for cap in [:4] do
    unless (Align.link .complete 32768 0 4 cap good right).isNone &&
        (Align.link .complete 32768 0 1 cap good good).isNone &&
        (Align.link .complete 32768 0 4 cap good (good++[0])).isNone do
      throw <| IO.userError "admission"
  IO.println s!"{cases} budgets, {count} candidate checks, {valid} unchanged suffixes"

def fees : IO Unit := do
  IO.println "phase,budget,insertions,extra_bits,extra_bytes"
  for p in [:8] do
    for cap in [:4] do
      match Align.select p cap with
      | none => IO.println s!"{p},{cap},NA,NA,NA"
      | some a =>
        let pad := Align.pieces p a
        let bits := (encode p pad).length
        let bytes := ceiling (p+bits)-ceiling p
        IO.println s!"{p},{cap},{pad.length},{bits},{bytes}"

def read (file : String) : IO Bytes := do return (← IO.FS.readBinFile file).toList
def name (file : String) := (System.FilePath.mk file).fileName.getD "missing"

def trial (dir : System.FilePath) (key : String) (msg a b : Bytes) : IO Unit := do
  let n := msg.length
  let some (ps,_) := rawRead .complete 32768 0 n a | throw <| IO.userError "origin"
  let p := Align.position ps
  let some direct := Splice.join .complete 32768 0 n a b | throw <| IO.userError "direct"
  let some aligned := Align.link .complete 32768 0 n 3 a b | throw <| IO.userError "aligned"
  let some solo := Align.link .complete 32768 0 n 1 a b | throw <| IO.userError "single"
  unless aligned.drop (aligned.length-b.length) == b && solo.drop (solo.length-b.length) == b &&
      aligned.length == a.length+b.length+Align.overhead p &&
      aligned.length ≤ solo.length do throw <| IO.userError "layout"
  IO.FS.writeBinFile (dir / (key++".bin")) ⟨msg.toArray⟩
  IO.FS.writeBinFile (dir / (key++".gz")) ⟨(Gzip.wrap {} msg aligned).toArray⟩
  IO.FS.writeBinFile (dir / (key++".1.gz")) ⟨(Gzip.wrap {} msg solo).toArray⟩
  IO.println s!"{key},{n},{a.length},{b.length},{p%8},{direct.length},{aligned.length},{solo.length},{aligned.length-direct.length}"
  (← IO.getStdout).flush

def experiment (dir : System.FilePath) (paths : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "pair,plain,left,right,phase,direct,aligned,single,cost"
  if paths.isEmpty then
    for i in [:8] do
      let x : Bytes := List.replicate i 255
      let a := pack (fixedBlock true (x.map LZ.Token.lit))
      let b := (pack (fixedBlock true [.lit 42])).modify 2 (fun b => b ||| 252)
      trial dir s!"case-{i}" (x++[42]) a b
  for (x,y) in paths.zip (paths.rotateLeft 1) do
    trial dir (name x++"-"++name y) ((← read x)++(← read y))
      (← read (x++".6.raw")) (← read (y++".6.raw"))

end AlignStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => AlignStudy.oracle
  | ["--fees"] => AlignStudy.fees
  | dir::files => AlignStudy.experiment dir files
  | _ => throw <| IO.userError "AlignStudy --oracle | --fees | DIR [FILE...]"
