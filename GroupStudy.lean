import RCompress.StudyBase

open RCompress LZ Zstd Zstd.Group

structure Log where
  mode : String
  width : Nat
  depth : Nat
  metric : Metrics
  sequences : Nat
  peak : Nat
  coded : Nat
  raw : Nat
  rle : Nat

def report (xs : Bytes) (b d : Nat) (priced : Bool) : IO Log := do
  let s := min 65536 b
  let e := engine (greedy s d) priced
  let chunks := turns xs b + 1
  let mut state := noTracks
  let mut left := xs
  let mut sequences := 0
  let mut search := 0
  let mut tested := 0
  let mut waves := 0
  let mut bytes := plainHeader.bytes.length
  let mut coded := 0
  let mut plain := 0
  let mut rle := 0
  let mut peak := 0
  for i in [:chunks] do
    let (piece,more) := left.splitAt b
    left := more
    let g := Graph.indexed Group.limits piece.toArray s d
    let ts := Graph.parse (Graph.greedy g (Graph.order _ _ _ _)) 0
    let qs := groups 0 ts
    let scans := g.measure 0 ts
    let (wire,next) := pick e state piece (i+1 == chunks)
    let calls := if priced then checks state.repeats qs else 0
    unless calls ≤ 20*qs.length && qs.length ≤ 43690 && scans.guarded ≤ d*(piece.length + 3*ts.length)
        && wire.payload.length ≤ piece.length do
      throw <| IO.userError "group counter bound"
    tested := tested + calls
    sequences := sequences + qs.length
    peak := max peak qs.length
    search := search + scans.visits + scans.guarded
    state := next
    bytes := bytes + 3 + wire.payload.length
    if wire.kind == 2 then
      coded := coded + 1
      waves := waves + (tallyCost (directCharge (fun _ => 0) 16) ts).rounds
    else
      waves := waves + LZ.rounds 16 piece.length
      if wire.kind == 1 then rle := rle+1 else plain := plain+1
  unless left.isEmpty && bytes == (Group.frame e b xs).length do
    throw <| IO.userError "report and frame disagree"
  let delay := min b xs.length
  let cells := s + 2*delay + peak + (if priced then 5*peak+20 else 0)
  let mode := if priced then "priced" else "direct"
  return ⟨mode,b,d,⟨bytes,search,tested,waves,delay,cells⟩,sequences,peak,coded,plain,rle⟩

def file (name : String) (xs : Bytes) : IO Unit := do
  let mut logs := #[]
  for b in [4096,32768,131072] do
    let base ← report xs b 16 false
    let opt ← report xs b 16 true
    unless opt.metric.bytes ≤ base.metric.bytes do throw <| IO.userError "repricing regression"
    logs := logs.push base |>.push opt
  let metrics := (logs.map Log.metric).toList
  for l in logs do
    let m := l.metric
    IO.println s!"{name},{xs.length},{l.width},{l.depth},{l.mode},{m.bytes},{m.search},{m.tests},{m.waves},{m.delay},{m.cells},{l.sequences},{l.peak},{l.coded},{l.raw},{l.rle},{survives metrics m}"
  (← IO.getStdout).flush

def switchWitness : IO Unit := do
  let src := Group.greedy 32 12
  let direct := engine src false
  let priced := engine src true
  for n in [5:128] do
    for k in [2:18] do
      for span in [1:7] do
        let a := (List.range n).map (fun i => UInt8.ofNat ((i/span)%k))
        let x := pick direct noTracks a false
        let y := pick priced noTracks a false
        if x.1.kind == 0 && y.1.kind == 2 && x.2.repeats != y.2.repeats then
          IO.println s!"separate states {n} {k} {span}: {x.1.bytes.length} {y.1.bytes.length} {repr y.2.repeats}"
          IO.println s!"{repr a}"
          return
  IO.println "no switch"

def main (args : List String) : IO Unit := do
  if args == ["--switch"] then return ← switchWitness
  IO.println "input,n,width,depth,mode,bytes,search,alias_tests,waves16,delay,cells,sequences,peak,coded,raw,rle,frontier"
  if args.isEmpty then
    for k in [1,17,257] do
      file s!"period-{k}" ((List.range 133120).map (fun i => UInt8.ofNat ((i%k)*77)))
  for path in args do
    file ((System.FilePath.mk path).fileName.getD path) (← IO.FS.readBinFile path).toList
