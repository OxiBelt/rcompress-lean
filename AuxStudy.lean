import RCompress.StudyBase

/-! Independent forward oracle. Enumerate raw command scripts before
    fitting the auxiliary code. Use a left-to-right exact-fill DP on
    each fixed histogram, with every unused symbol still available. -/
open RCompress Wire PrefixCode Brotli Brotli.Run
namespace Study

structure Step where
  symbol : Nat
  width : Nat
  take : Nat
  run : Nat

def alternatives (last prev count : Nat) : List Step :=
  let direct := (List.range 16).map fun i => Step.mk i i 1 0
  let reps := [16,17].flatMap fun s =>
    let r := if s = 16 then 4 else 8
    let k := if prev = s then count else 0
    (List.range r).map fun x =>
      let next := if k = 0 then x+3 else r*(k-2)+3+x
      Step.mk s (if s = 16 then last else 0) (next-k) next
  direct ++ reps

def scripts (last prev count : Nat) (xs : List Nat) : Nat → List (List Nat)
  | 0 => if xs.isEmpty then [[]] else []
  | fuel+1 =>
    if xs.isEmpty then [[]] else
    (alternatives last prev count).flatMap fun a =>
      if a.take > 0 && xs.take a.take == List.replicate a.take a.width then
        let next := if a.width = 0 then last else a.width
        (scripts next a.symbol a.run (xs.drop a.take) fuel).map (a.symbol :: ·)
      else []

def lower (a : Option Nat) (b : Nat) := some (min b (a.getD b))

def expected (xs : List Nat) : Option Nat := Id.run do
  let names := [1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]
  let widths := #[2,4,3,2,2,4]
  let ordered := names.map (fun w => xs.count w)
  let extras := 2*xs.count 16 + 3*xs.count 17
  let mut winner := none
  for skip in [0,2,3] do
    if (ordered.take skip).sum != 0 then continue
    if (ordered.filter (· != 0)).length == 1 then
      winner := lower winner (2+2*(18-skip)+extras)
    let mut row : Array (Option Nat) := (Array.replicate 33 none).set! 0 (some (2+extras))
    for count in ordered.drop skip do
      let mut next := Array.replicate 33 none
      for m in [:33] do
        let some price := row[m]! | continue
        if m == 32 then
          if count == 0 then next := next.set! 32 (lower next[32]! price)
          continue
        for w in [:6] do
          if w == 0 && count != 0 then continue
          let new := m + (if w == 0 then 0 else 32 / 2^w)
          if new ≤ 32 then
            let bits := price + widths[w]! + w*count
            next := next.set! new (lower next[new]! bits)
      row := next
    if let some charge := row[32]! then winner := lower winner charge
  return winner

def tiny (limit : Nat) (ws : List Nat) : Option Nat :=
  let lengths := (ws.filter (· != 0)).mergeSort
  let n := lengths.length
  if [[1,1],[1,2,2],[1,2,3,3],[2,2,2,2]].contains lengths then
    some (4+n*((limit-1).log2+1)+(if n = 4 then 1 else 0))
  else none

/-- At most six nonzero leaves imply depth at most five for a
    complete binary code. Enumerate with exact denominator 32. -/
def vectors (mass : Nat) : Nat → List (List Nat)
  | 0 => if mass == 0 then [[]] else []
  | n+1 => (List.range 6).flatMap fun w =>
    let part := if w == 0 then 0 else 32 / 2^w
    if part ≤ mass then (vectors (mass-part) n).map (w::·) else []

def probe (limit : Nat) (ws : List Nat) (xs : Bits) : IO Unit := do
  let some (book,[]) := (prefixCode limit).run xs | throw <| IO.userError "decoder rejected"
  for i in [:limit] do
    if width ws i == 0 then
      if ! (book.word i).isEmpty then throw <| IO.userError "unexpected width"
    else
      unless book.word i == word .shorterFirst ws i &&
          book.symbol.run (book.word i) == some (i,[]) do
        throw <| IO.userError "wrong canonical code"

def check (size : Nat) : IO Unit := do
  let mut cases := 0
  let mut scriptsSeen := 0
  let mut simple := 0
  let mut complex := 0
  let mut ties := 0
  for n in [2:size+1] do
    for ws in vectors 32 n do
      if ws.getLast? == some 0 then continue
      let all := scripts 8 99 0 ws n
      scriptsSeen := scriptsSeen+all.length
      let some reference := (all.filterMap expected).min? | throw <| IO.userError "oracle empty"
      let some bits := Aux.write ws | throw <| IO.userError "missing complex code"
      if bits.length != reference then throw <| IO.userError s!"complex optimum {ws} {reference} {bits.length}"
      for limit in [n,256] do
        let small := tiny limit ws
        let target := min reference (small.getD reference)
        let proposed := Run.describe limit ws
        let some out := proposed | throw <| IO.userError "empty selection"
        let some alt := Aux.Factor.header limit ws | throw <| IO.userError "no shared solution"
        if alt.length != target then throw <| IO.userError "shared price mismatch"
        probe limit ws alt
        if out.length != target then throw <| IO.userError s!"wire optimum {ws} {target} {out.length}"
        if let some s := small then
          if s < reference then simple := simple+1
          else if s > reference then complex := complex+1
          else ties := ties+1
        probe limit ws out
      cases := cases+1
  IO.println s!"{cases} complete arrays, {scriptsSeen} scripts, {2*cases} wire minima"
  IO.println s!"simple wins {simple}, complex wins with simple available {complex}, ties {ties}"
def greedy (b : Piece) := program b.before b.value b.size (budget b.before b.value b.size)
def comma := "source,part,bytes,active,explicit,runs,direct,greedy,joint,skip,fields,unused,commands,bodyBits"

def record (name part : String) (size alphabet : Nat) (widths : List Nat) : IO Unit := do
  let ds := Aux.trim widths
  let runs := pieces 8 ds
  let tags := (runs.flatMap greedy).map Op.symbol
  let some direct := expected ds | throw <| IO.userError "direct"
  let some greedyBits := expected tags | throw <| IO.userError "greedy"
  let some winner := Aux.choose runs | throw <| IO.userError "joint"
  let some c := buildCL winner.skip winner.es | throw <| IO.userError "aux"
  let some ops := spell (Aux.quote c winner.ds) runs | throw <| IO.userError "spell"
  let some wire := Aux.realize runs winner | throw <| IO.userError "missing bits"
  probe alphabet widths wire
  let hist := ops.map Op.symbol
  let unused := (Aux.live (placeLengths winner.ds)).filter (fun i => !hist.contains i)
  let body := (Run.encode c ops).length
  unless wire.length == winner.price && expected hist == some winner.price &&
      winner.price ≤ direct && winner.price ≤ greedyBits do
    throw <| IO.userError s!"fixed histogram disagreement {part} {winner.price} {expected hist}"
  IO.println s!"{name},{part},{size},{(Tiny.support ds).length},{ds.length},{runs.length},{direct},{greedyBits},{winner.price},{winner.skip},{winner.es.length},{unused.length},{ops.length},{body}"

def synthetic : IO Unit := do
  IO.println comma
  for k in [1:11] do
    let ws := List.replicate (2^k) k
    record "flat" (toString k) 0 1128 ws
    record "late" (toString k) 0 1128 (List.replicate (1128-2^k) 0 ++ ws)
  let deepest := List.range' 1 15 ++ [15]
  record "deep" "0" 0 1128 deepest
  record "deep" "1" 0 1128 ((List.replicate 1112 0) ++ deepest)
  record "deep" "2" 0 1128 (deepest.flatMap (fun v => (List.replicate 69 0 ++ [v])))
  for n in [1,2,3,4,9,10,11,12,13,14] do
    let lengths := [1] ++ List.replicate n 0 ++ [1]
    let choices := scripts 8 99 0 lengths lengths.length
    let some answer := (choices.filterMap expected).min? | throw <| IO.userError "no scripts"
    let some bits := Aux.write lengths | throw <| IO.userError "missing gap"
    unless bits.length == answer do throw <| IO.userError "zero gap"
    record "gap" (toString n) 0 256 lengths

def run (file : String) : IO Unit := do
  let input ← IO.FS.readBinFile file
  let name := (System.FilePath.mk file).fileName.getD file
  IO.println comma
  let segment (part : String) (xs : ByteArray) : IO Unit := do
    let ws := learned 15 256 (xs.toList.map UInt8.toNat)
    if used ws 15 == 32768 then record name part xs.size 256 ws
    else
      unless xs.toList.all (· == xs[0]!) do throw <| IO.userError "incomplete learned tree"
      IO.eprintln s!"singleton {name} {part} {xs.size}"
  segment "whole" input
  for start in [0:input.size:16384] do
    segment (toString start) (input.extract start (start+16384))

end Study

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Study.check 6
  | ["--tiny"] => Study.check 5
  | ["--synthetic"] => Study.synthetic
  | [file] => Study.run file
  | _ => throw <| IO.userError "AuxStudy --oracle | --tiny | --synthetic | file"
