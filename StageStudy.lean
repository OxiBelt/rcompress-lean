import RCompress.StudyBase
open RCompress Zstd Zstd.BitPath

structure Counters where
  visits : Nat := 0
  direct : Nat := 0
  once : Nat := 0
  priced : Nat := 0
  live : Nat := 0
  staged : Nat := 0
  peak : Nat := 0
  peakPrice : Nat := 0
  blocks : Nat := 0
  changed : Nat := 0
  bytes : Nat := 6
  tuned : Nat := 6
  state : Tracks := noTracks

def piece (a : Counters) (xs : Bytes) (b k depth : Nat) (compare : Bool) : IO Counters := do
  let graph := Estimate.graph k b depth xs
  let bank := cache graph
  let l := horizon ((Estimate.source k b depth).tokens xs)
  let t := Stage.compute graph l
  let direct := if compare then build graph l else #[]
  let rows := view t.rows
  let mut out := a
  for i in [:xs.length] do
    let labels := (rows i).map Entry.label
    let n := labels.length
    let pending := (t.book[i]?.getD default).count
    let visit := BitPath.visits i l
    let made := proposed bank rows i
    unless n ≤ 3 && pending ≤ 4 &&
        pending*visit + made ≤ 4*(k+l+1) do throw <| IO.userError "staging bound"
    if compare then
      let other := (view direct i).map Entry.label
      unless other.length == labels.length && labels.all (fun x => other.contains x) do
        throw <| IO.userError "different price sets"
    out := {out with
      visits := out.visits+visit, direct := out.direct+visit*made, once := out.once+made,
      priced := out.priced+visit*pending, live := out.live+n, staged := out.staged+pending,
      peak := max out.peak n, peakPrice := max out.peakPrice pending}
  let entry := (start graph 0 :: rows 0).minOn (fun x => x.label.bits) (by simp)
  let ts := entry.tokens graph
  let mut different := 0
  if compare then
    let other := (start graph 0 :: view direct 0).minOn (fun x => x.label.bits) (by simp)
    if ts != other.tokens graph then different := 1
  let pool := Group.pool ts
  let qs := Group.groups 0 ts
  let some new := DP.coded true out.state.repeats qs | throw <| IO.userError "lost aliases"
  let offer : Group.Offer := ⟨Literals.store pool ++ Group.pack new,
    ⟨Group.endpoint out.state.repeats qs,out.state.tree,Group.tables out.state.tables qs⟩⟩
  let (block,next) := Group.choose out.state xs false offer
  return {out with
    blocks := out.blocks + 1, changed := out.changed + different, state := next,
    bytes := out.bytes+3+min (selectBlock false xs).payload.length (Estimate.serialized ts),
    tuned := out.tuned+block.bytes.length}

def report (name : String) (xs : Bytes) (compare : Bool) : IO Unit := do
  let b := 4096
  let mut more := xs
  let mut a : Counters := {}
  for _ in [:Group.turns xs b + 1] do
    let (x,tail) := more.splitAt b
    more := tail
    a ← piece a x b 128 16 compare
  let changed := if compare then toString a.changed else ""
  let staged := a.once+a.priced
  let front := if a.direct ≤ staged then "direct" else "direct+staged"
  IO.println s!"{name},{xs.length},{a.blocks},{a.visits},{a.direct},{a.once},{a.priced},{staged},{a.live},{a.staged},{a.peak},{a.peakPrice},{a.bytes},{a.tuned},{changed},{front}"
  (← IO.getStdout).flush

def findTie : IO Unit := do
  let pure := BitPath.full 31
  let staged := Stage.source 131071 131072 31 131071
  for n in [8:18] do
    for xs in Experiments.words n do
      if xs.head? != some 0 then continue
      let a := pure.tokens xs
      let b := staged.tokens xs
      if a == b then continue
      let before := Group.frame (Group.engine pure false) 64 xs
      let after := Group.frame (Group.engine staged false) 64 xs
      if before == after then continue
      IO.println s!"distinct frames on {xs} with {score a} and {score b} bits"
      IO.println s!"{repr a} {before}"
      IO.println s!"{repr b} {after}"
      return
  IO.println "no difference through length 17"

def main (args : List String) : IO Unit := do
  if args == ["--ties"] then return ← findTie
  IO.println "input,n,blocks,visits,direct,once,adjustments,staged,entries,pending,peak_entries,peak_pending,direct_bytes,priced_bytes,changed_blocks,frontier"
  if args.isEmpty then
    for n in [1,17,129,251] do
      report s!"period-{n}" ((List.range 512).map fun i => UInt8.ofNat (i%n)) true
  let compare := args.head? == some "--compare"
  let paths := if compare then args.tail else args
  for path in paths do
    report ((System.FilePath.mk path).fileName.getD path) (← IO.FS.readBinFile path).toList compare
