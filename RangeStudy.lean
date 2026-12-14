import RCompress.StudyBase

open RCompress LZ Deflate Deflate.Reprice

def widths : Array Nat := #[2,3,4,5,6,8,12,16,24,32,64]

def plan (b : Nat) : RMQ.Plan := ⟨max 1 b,by omega,258⟩

structure Meter where
  spans : Nat := 0
  scalar : Nat := 0
  lanes : Array RMQ.Events := Array.replicate widths.size {}

def meter (fees : Array RMQ.Run) (i : Nat) (m : Meter) (s : Span) : Meter := Id.run do
  let n := s.hi + 1 - s.lo
  if n < 2 then return {m with spans := m.spans+1,scalar := m.scalar+n}
  let mut a := m.lanes
  for k in [:widths.size] do
    let p := plan widths[k]!
    let ev := RMQ.events p fees i s.lo n
    a := a.modify k (fun v => v.plus ev)
  return {spans := m.spans+1,scalar := m.scalar,lanes := a}

structure Measurement where
  width : Nat
  totals : RMQ.Events
  merges : Nat
  writes : Nat
  slots : Nat
  setup : Nat

def Measurement.compares (m : Measurement) := m.totals.loads + m.merges
def Measurement.loads (m : Measurement) := m.totals.loads + m.totals.prices + m.setup
def Measurement.stores (m : Measurement) := m.writes + m.setup + m.slots

def Measurement.dominates (m n : Measurement) : Bool :=
  m.compares ≤ n.compares && m.loads ≤ n.loads && m.stores ≤ n.stores && m.slots ≤ n.slots &&
    (m.compares < n.compares || m.loads < n.loads || m.stores < n.stores || m.slots < n.slots)

def account (name mode : String) (rows : Nat → List Span) (fees : Array RMQ.Run)
    (n : Nat) : IO Unit := do
  let mut m := ({} : Meter)
  for i in [:n] do m := (rows i).foldl (meter fees i) m
  let mut records := #[]
  let mut full := 0
  for k in [:widths.size] do
    let b := widths[k]!
    let e := m.lanes[k]!.plus ⟨m.scalar,0,m.scalar⟩
    let total := e.loads + (b-1)*e.cached
    if k == 0 then full := total
    unless total == full && e.prices ≤ full do throw <| IO.userError "work conservation"
    records := records.push (Measurement.mk b e (n+1-(n+1)/b) (n/b+1)
      ((plan b).slots+1) (if mode == "fixed" then 0 else 259))
  let base : Measurement := ⟨0,⟨full,0,full⟩,0,0,0,0⟩
  records := records.push base
  for a in records do
    let good := !records.any (fun z => z.dominates a)
    let e := a.totals
    IO.println s!"{name},{mode},{n},{m.spans},{a.width},{e.singles},{e.cached},{e.prices},{a.merges},{a.writes},{a.slots},{a.setup},{a.compares},{a.loads},{a.stores},{good}"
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
  IO.println "input,mode,bytes,spans,width,single_reads,group_reads,price_reads,maintain_cmp,group_stores,hit_records,price_setup,score_cmp,loads,stores,frontier"
  if args.isEmpty then
    for n in [258,2048,16384] do
      report s!"zero{n}" (List.replicate n 0)
      report s!"period{n}" ((List.range n).map fun i => UInt8.ofNat (i%101))
      report s!"prefix{n}" ((List.range n).map fun i => UInt8.ofNat (if i%7 == 0 then i/7 else 0))
      report s!"ramp{n}" ((List.range n).map fun i => UInt8.ofNat (i*i/251%251))
  for file in args do
    report ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
