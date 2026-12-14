import RCompress.StudyBase

open RCompress Wire PrefixCode Brotli.Write Train
namespace Trial
open Brotli.Run.Dual

def oracle : IO Unit := do
  let mut tested := 0
  let mut targets := 0
  let mut scans := 0
  let mut trials := 0
  let mut one := 0
  for w in [0,3,8,12] do
    for n in [1:21] do
      let ws := List.replicate n w ++ [1,3,2,3,1,2,0,0,3]
      let bs := Brotli.Run.pieces 8 ws
      let curve := model bs
      let h := top curve
      let best := peak bs
      let approx := once bs
      unless best.probes ≤ (h+1).log2+1 && approx.score ≤ best.score && curve.work == 660 do
        throw <| IO.userError "probe bounds"
      let mut high := 0
      for i in [:h+2] do
        let f := gain curve i
        high := max f high
        scans := scans+1
      unless high == best.score && gain curve best.price == high do
        throw <| IO.userError "brute peak differs"
      if approx.score == high then one := one+1
      for t in [0,1,high/2,high-1,high,high+1,high+16,high*2] do
        let x := focus bs t
        unless x.probes ≤ (h+1).log2+2 && (decide (x.score ≥ t) == decide (high ≥ t)) &&
            gain curve x.price == x.score do throw <| IO.userError "incorrect interval cut"
        targets := targets+1
        trials := trials+x.probes
      tested := tested+1
  IO.println s!"{tested} curves, {scans} grid points, {one} first-price peaks, {targets} targets, {trials} jumps"

structure Log where
  base : Nat := 0
  curves : Nat := 0
  single : Nat := 0
  peak : Nat := 0
  peakProbes : Nat := 0
  jumps : Nat := 0
  tight : Nat := 0
  slack : Nat := 0
  worst : Nat := 0

def check (hist w : List Nat) (e : Entry) (found : Nat) (l : Log) : IO Log := do
  if reject hist e w then return l
  let need := e.total - PM.pathCost hist w
  let (literal,a) := assess .once hist.length need w
  let (strong,b) := assess .peak hist.length need w
  let (jump,c) := assess .target hist.length need w
  unless literal ≤ strong && jump ≤ strong && strong ≤ found &&
      decide (need ≤ strong) == decide (need ≤ jump) do
    throw <| IO.userError s!"lower bound {literal} {strong} {jump} {found} vs {need}"
  return {
    base := l.base+1
    curves := l.curves+a
    single := l.single+(decide (need ≤ literal)).toNat
    peak := l.peak+(decide (need ≤ strong)).toNat
    peakProbes := l.peakProbes+b
    jumps := l.jumps+c
    tight := l.tight+(decide (found = strong)).toNat
    slack := l.slack+(found-strong)
    worst := max l.worst (found-strong)
  }

def report := "source,segment,budget,rows,priced,curves,singleCuts,peakCuts,bisectProbes,targetProbes,tight,slack,worst,header,payload"

def record (name label : String) (xs : Bytes) : IO Unit := do
  let ws := symbols xs
  let histogram := histogram 256 ws
  if Uniform ws then
    IO.println s!"{name},{label},0,0,0,0,0,0,0,0,0,0,0,12,0"
    return
  let mut best := none
  let mut stats : Log := {}
  let mut count := 0
  for (g,j) in (Extension.steps histogram 21).zipIdx do
    for w in (distinctRows (Extension.family histogram g)).reverse do
      count := count+1
      let some found := quote histogram w | throw <| IO.userError "bad header"
      if let some previous := best then
        stats ← check histogram w previous found.book.bits.length stats
        if previous.total ≤ found.total then continue
      else
        stats := {stats with base := 1}
      best := some found
    let some b := best | throw <| IO.userError "no choice"
    IO.println s!"{name},{label},{j},{count},{stats.base},{stats.curves},{stats.single},{stats.peak},{stats.peakProbes},{stats.jumps},{stats.tight},{stats.slack},{stats.worst},{b.book.bits.length},{b.data}"
  let some selected := Prune.search .target 21 256 ws | throw <| IO.userError "pruned"
  let some baseline := best | throw <| IO.userError "unpruned"
  unless selected.book.bits == baseline.book.bits && selected.data == baseline.data do
    throw <| IO.userError "selected wire"

def corpus (file : String) : IO Unit := do
  let input ← IO.FS.readBinFile file
  let name := (System.FilePath.mk file).fileName.getD file
  IO.println report
  record name "whole" input.toList
  for n in [64,256,1024] do record name s!"head{n}" (input.extract 0 n).toList
  for n in [0:input.size:16384] do record name (toString n) (input.extract n (n+16384)).toList
structure Axis where
  rows : Nat
  queries : Nat
  visits : Nat

def axis (grids models points : Nat) : Axis :=
  ⟨grids*(32274+1188),grids*828+models*648,points*660⟩

def cheaper (a b : Axis) :=
  a.rows ≤ b.rows && a.queries ≤ b.queries && a.visits ≤ b.visits &&
  (a.rows < b.rows || a.queries < b.queries || a.visits < b.visits)

def frontiers (reference data : String) : IO Unit := do
  let old := (← IO.FS.lines reference).extract 1
  let reports := (← IO.FS.lines data).extract 1
  unless old.size == reports.size do throw <| IO.userError "missing study rows"
  let mut kept := Array.replicate 4 0
  let mut totals := Array.replicate 4 0
  IO.println "input,segment,budget,mode,headerCells,groupQueries,lineVisits,frontier"
  for (a,b) in old.zip reports do
    let prior := a.splitOn ","
    let next := b.splitOn ","
    let v := next.toArray.map (fun x => x.toNat?.getD 0)
    unless prior.take 2 == next.take 2 && prior[3]! == next[2]! && prior[6]! == next[3]! && prior[7]! == next[4]! &&
        prior[9]! == next[13]! && prior[10]! == next[14]! do
      throw <| IO.userError s!"mismatched result {a} and {b}"
    let m := v[5]!
    let modes := [("base",axis m 0 0),("once",axis (m-v[6]!) m m),
      ("peak",axis (m-v[7]!) m v[8]!),("target",axis (m-v[7]!) m v[9]!)]
    for ((name,c),i) in modes.zipIdx do
      let active := !(modes.any fun (_,x) => cheaper x c)
      if active then kept := kept.modify i (·+1)
      totals := totals.modify i (·+(c.rows+c.queries+c.visits))
      IO.println s!"{next[0]!},{next[1]!},{next[2]!},{name},{c.rows},{c.queries},{c.visits},{active}"
  IO.eprintln s!"Pareto counts {kept}, illustrative equal costs over all budgets {totals}"

end Trial

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Trial.oracle
  | ["--frontier",reference,data] => Trial.frontiers reference data
  | [file] => Trial.corpus file
  | _ => throw <| IO.userError "DualStudy --oracle | --frontier REFERENCE DATA | file"
