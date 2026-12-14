import RCompress.StudyBase

open RCompress LZ Deflate Deflate.Reprice

def widths : Array Nat := #[2,3,4,5,6,8,12,16,24,32,64]

def plan (b : Nat) : RMQ.Plan := ⟨max 1 b,by omega,258⟩

structure Batch where
  scalar : Nat := 0
  lanes : Array RMQ.Meter

def update (fees : Array RMQ.Run) (i : Nat) (m : Batch) (s : Span) : Batch := Id.run do
  let n := s.hi+1-s.lo
  if n < 2 then return {m with scalar := m.scalar+n}
  let mut a := m.lanes
  for k in [:widths.size] do
    let p := plan widths[k]!
    a := a.modify k (RMQ.interval p fees i s.lo n)
  return {m with lanes := a}

structure Point where
  method : String
  width : Nat
  gets : Nat
  fills : Nat
  score : Nat
  guards : Nat
  loads : Nat
  stores : Nat
  slots : Nat

def Point.tests (x : Point) := x.score+x.guards

def Point.dominates (m n : Point) : Bool :=
  m.tests ≤ n.tests && m.loads ≤ n.loads && m.stores ≤ n.stores && m.slots ≤ n.slots &&
    (m.tests < n.tests || m.loads < n.loads || m.stores < n.stores || m.slots < n.slots)

def account (name mode : String) (rows : Nat → List Span) (fees : Array RMQ.Run)
    (n : Nat) : IO Unit := do
  let mut m : Batch := {lanes := widths.map (fun b => RMQ.meter (plan b) n)}
  for k in [:n] do
    let i := n-1-k
    m := (rows i).foldl (update fees i) m
  let mut records := #[]
  let mut full := 0
  let setup := if mode == "fixed" then 0 else 259
  for k in [:widths.size] do
    let b := widths[k]!
    let p := plan b
    let v := m.lanes[k]!
    let e := v.data.plus ⟨m.scalar,0,m.scalar⟩
    let total := e.loads + (b-1)*e.cached
    if k == 0 then full := total
    let used := v.misses
    let merges := n+1-(n+1)/b
    let store := n/b+1
    let cmp := RMQ.compares p e used
    unless total == full && used ≤ (n+1)/b && used ≤ e.cached && cmp ≤ full &&
        cmp ≤ e.loads+merges && cmp+(b-1)*(e.cached-used) == total do
      throw <| IO.userError "miss or comparison bound"
    records := records.push (Point.mk "rolling" b e.cached store (e.loads+merges) 0
      (e.loads+e.prices+setup) (store+p.slots+1+setup) (p.slots+1))
    records := records.push (Point.mk "demand" b e.cached used cmp e.cached
      (RMQ.reads p e used + e.prices + setup) (used+p.slots+setup) p.slots)
  records := records.push (Point.mk "scalar" 0 0 0 full 0 (2*full) 0 0)
  for a in records do
    let good := !records.any (fun z => z.dominates a)
    IO.println s!"{name},{mode},{n},{a.method},{a.width},{a.gets},{a.fills},{a.score},{a.guards},{a.tests},{a.loads},{a.stores},{a.slots},{good}"
  (← IO.getStdout).flush

def report (name : String) (xs : Bytes) : IO Unit := do
  let t := indexed [] xs 65536 16
  let s := t.start (Graph.order limits _ 65536 16) coder
  let z := hard xs
  let ds := s.book.distances.toArray
  let rows := Method.guided.rows t.graph ds z (flags ds z)
  account name "fixed" t.graph.spans (RMQ.build Shortest.lengthCost 258) xs.length
  account name "trained" rows (RMQ.build (separate s.book z).lengthCost 258) xs.length

def main (args : List String) : IO Unit := do
  IO.println "input,mode,bytes,method,width,queries,fills,score_cmp,guards,tests,loads,stores,hit_records,frontier"
  if args.isEmpty then
    for n in [258,2048,16384] do
      report s!"zero{n}" (List.replicate n 0)
      report s!"period{n}" ((List.range n).map fun i => UInt8.ofNat (i%101))
      report s!"prefix{n}" ((List.range n).map fun i => UInt8.ofNat (if i%7 == 0 then i/7 else 0))
      report s!"ramp{n}" ((List.range n).map fun i => UInt8.ofNat (i*i/251%251))
  for file in args do
    report ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
