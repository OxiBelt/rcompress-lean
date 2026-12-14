import RCompress.StudyBase

open RCompress LZ Zstd Zstd.Group

structure ParseInfo where
  literals : Bytes
  requests : List Sequence
  replay : Nat
  work : Graph.Work
  fees : Nat
  suffix : Nat

def description (ts : List Token) (w : Graph.Work) (table : Nat) : ParseInfo :=
  ⟨pool ts,groups 0 ts,(tallyCost (directCharge (fun _ => 0) 16) ts).rounds,w,
    Bellman.sum Estimate.price ts,table⟩

def choices (xs : Bytes) (s d k : Nat) : IO (ParseInfo × ParseInfo) := do
  let g := Graph.indexed Group.limits xs.toArray s d
  let greedy := Graph.parse (Graph.greedy g (Graph.order _ _ _ _)) 0
  let counts := g.measure 0 greedy
  let base := description greedy ⟨counts.visits,counts.guarded,0⟩ 0
  let restricted := {g with limits := Estimate.restricted k}
  let dp := Bellman.parse (Bellman.intervals restricted Estimate.price
    (Graph.order (Estimate.restricted k) _ s d) (Estimate.ordered _) (Estimate.separate k)) 0
  let runs := RunEnds.table g.input
  let mut w : Graph.Work := {}
  for i in [:g.input.size] do
    w := w.plus (restricted.measured (RunEnds.atPos runs) i)
  let solved := description dp w (g.input.size+1)
  return (base,solved)

structure Bid where
  offer : Offer
  cells : Nat
  aliases : Nat
  waves : Nat

def quoteBlock (p : ParseInfo) (old : Tracks) (retune : Bool) : IO Bid := do
  let qs := p.requests
  let mut effort := 0
  let mut values := qs
  if retune then
    let some (ds,_) := Zstd.requests old.repeats qs | throw <| IO.userError "lost requests"
    let some edited := DP.coded true old.repeats qs | throw <| IO.userError "lost path"
    effort := (DP.scan (DP.start old.repeats) {} ds).maskedSlots
    values := edited
  let cells := p.suffix + qs.length + (if retune then 5*qs.length + 20 else 0)
  let o : Offer := ⟨Literals.store p.literals ++ Group.pack values,
    ⟨endpoint old.repeats qs,old.tree,tables old.tables qs⟩⟩
  return ⟨o,cells,effort,p.replay⟩

inductive Mode where
  | direct | priced | path | tuned | combined
  deriving BEq, Repr

def Mode.name : Mode → String
  | .direct => "direct"
  | .priced => "priced"
  | .path => "dp-direct"
  | .tuned => "dp"
  | .combined => "portfolio"

structure Sample where
  name : String
  tracks : Tracks := noTracks
  size : Nat := 6
  search : Graph.Work := {}
  setup : Nat := 0
  tests : Nat := 0
  waves : Nat := 0
  cells : Nat := 0
  saved : Nat := 0
  switches : Nat := 0

def charge (r : Sample) (m : Mode) (s : Nat) (plain solved : ParseInfo)
    (xs : Bytes) (last : Bool) : IO Sample := do
  let first := if m == .direct || m == .priced then plain else solved
  let priced := m != .direct && m != .path
  let a ← quoteBlock first r.tracks priced
  let mut best := a
  let mut cells := s + 2*xs.length + a.cells
  let mut effort := a.aliases
  let mut setup := s + 6*xs.length + (if first.suffix > 0 then xs.length else 0)
  let mut work := first.work
  let mut saved := 0
  if m == .combined then
    let b ← quoteBlock plain r.tracks true
    let x := (selectBlock last xs).payload.length
    if b.offer.payload.length < a.offer.payload.length then
      saved := min x a.offer.payload.length - min x b.offer.payload.length
      best := b
    effort := effort+b.aliases
    cells := cells+s+2*xs.length+b.cells
    setup := setup+s+6*xs.length
    work := work.plus plain.work
  let (encoded,tracks) := choose r.tracks xs last best.offer
  let waves := if encoded.kind == 2 then best.waves else LZ.rounds 16 xs.length
  return { r with
    tracks, size := r.size + 3 + encoded.payload.length, search := r.search.plus work,
    setup := r.setup+setup, tests := r.tests+effort, waves := r.waves+waves, cells := max r.cells cells,
    saved := r.saved+saved, switches := r.switches+(if 0 < saved then 1 else 0) }

def Sample.asMetric (r : Sample) (delay : Nat) : Metrics :=
  ⟨r.size,r.setup+r.search.visits+r.search.compared+r.search.priced,r.tests,r.waves,delay,r.cells⟩

structure Point where
  width : Nat
  sample : Sample
  floor : Nat
  metric : Metrics

def series (xs : Bytes) (b d k : Nat) : IO (List Point) := do
  let modes := [Mode.direct,Mode.priced,Mode.path,Mode.tuned,Mode.combined]
  let s := min 65536 b
  let mut left := xs
  let mut summary := modes.map fun m => Sample.mk m.name noTracks 6 {} 0 0 0 0 0 0
  let mut floor := 6
  let count := turns xs b + 1
  for i in [:count] do
    let (chunk,rest) := left.splitAt b
    left := rest
    let last := i+1 == count
    let (p,q) ← choices chunk s d k
    let mut next := #[]
    for m in modes, row in summary do
      next := next.push (← charge row m s p q chunk last)
    summary := next.toList
    floor := floor + Estimate.lower chunk last q.fees
  let [a,z,p,q,u] := summary | throw <| IO.userError "missing samples"
  unless left.isEmpty && floor ≤ p.size && z.size ≤ a.size && q.size ≤ p.size &&
      u.size ≤ p.size && u.size ≤ a.size do throw <| IO.userError "size regression"
  return summary.map fun r => ⟨b,r,floor,r.asMetric (min b xs.length)⟩

def evaluate (name : String) (xs : Bytes) : IO Unit := do
  let mut out := []
  for width in [4096,32768,131072] do
    out := out ++ (← series xs width 16 258)
  let values := out.map Point.metric
  for p in out do
    let r := p.sample
    let m := p.metric
    IO.println s!"{name},{xs.length},{p.width},{r.name},{m.bytes},{r.search.visits},{r.search.compared},{r.search.priced},{m.search},{m.tests},{m.waves},{m.delay},{m.cells},{p.floor},{r.switches},{r.saved},{survives values m}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,n,width,plan,bytes,visits,compared,prices,work,aliases,waves16,delay,cells,graph_floor,local_wins,local_bytes,frontier"
  if args.isEmpty then
    for n in [1,4,17,259] do
      evaluate s!"period-{n}" ((List.range 4096).map fun i => UInt8.ofNat ((i%n)*37))
  for arg in args do
    evaluate ((System.FilePath.mk arg).fileName.getD arg) (← IO.FS.readBinFile arg).toList
